# -*- coding: utf-8 -*-
"""Build quantum_number_status.csv and the edition 2 overlay from the readers' status files, the listing text,
and the database's own charge-measurement nodes and decay modes.

Usage: python -I -B -X utf8 build_qn_status.py <pdgall-2026.0.sqlite> <census-ed2 folder>
Reads  work/qn_status_part1..3.tsv, work/headers.jsonl, tools/listing_map.txt (all under the census-ed2 folder).
Writes quantum_number_status.csv and overlay_ed2.json in the census-ed2 folder.

One status row per particle row of the database (and the entry without a row) and per quantity J, P, charge.
Census-made antiparticle rows are not listed: they keep IMPORT."""
import csv
import hashlib
import io
import json
import os
import sqlite3
import sys
from collections import Counter, defaultdict

DB, ED2 = sys.argv[1], sys.argv[2]
WORK = os.path.join(ED2, "work")
con = sqlite3.connect("file:%s?mode=ro" % DB.replace("\\", "/"), uri=True)


def q(sql, args=()):
    return con.execute(sql, args).fetchall()


# ----- the listing files and their text -----
file_of, text_of, printed = {}, {}, {}
for line in open(os.path.join(WORK, "headers.jsonl"), encoding="utf-8"):
    r = json.loads(line)
    t = " ".join([r["header"]] + [s for _, s in r.get("spin_parity_sections", [])] + [s for _, s in r["body_hits"]])
    for nd in r["nodes"]:
        file_of[nd], text_of[nd] = r["file"], t
        printed[nd] = r["printed_status"]

for e in ("Q001", "Q002", "Q003"):
    printed[e] = [x + " (printed on the joint Light Quarks (u, d, s) listing)" for x in printed.get(e, [])]

# ----- the readers' entry-level statuses -----
status = {}
for i in (1, 2, 3):
    with open(os.path.join(WORK, "qn_status_part%d.tsv" % i), encoding="utf-8") as fh:
        rd = csv.reader(fh, delimiter="\t", quoting=csv.QUOTE_NONE)
        next(rd)
        for rec in rd:
            if not rec or not rec[0].strip():
                continue
            rec = [x.strip() for x in (rec + [""] * 7)[:7]]
            e, qty, st, strength, quote, source, note = rec
            status[(e, qty)] = dict(status=st, strength=strength, quote=quote, source=source, note=note, by="reader")


def page_of(source):
    return source.split("p", 1)[1] if source.startswith(("SECTION p", "SENTENCE p")) else ("1" if source == "HEADER" else "")


# ----- the session's corrections to the readers (each with its reason) -----
LAMBDAC_PARITY = "The parity of the Λ+ c is deﬁned to be positive (as are the parities of the proton, neutron, and Λ)."
assert LAMBDAC_PARITY in text_of["S033"]
CORRECTIONS = [
    (("M129", "charge"), dict(status="NOT-STATED", strength="", quote="", source="",
                              note="the sentence is conditional ('If due to strong decays'); a charge from a named seen decay is handled below")),
    (("M212", "J"), dict(status="QUARK-MODEL", strength="", note="'Properties consistent with the psi2(1 3D2) c cbar state': J from the identification with a quark-model level; header says I, J, P need confirmation")),
    (("M212", "P"), dict(status="QUARK-MODEL", strength="", note="'Properties consistent with the psi2(1 3D2) c cbar state': P from the identification with a quark-model level; header says I, J, P need confirmation")),
]
for e in ("M072", "M025", "M073"):
    for qty in ("J", "P"):
        CORRECTIONS.append(((e, qty), dict(strength="conditional",
                                           note="from production in e+ e- via single-photon annihilation: rests on the conservation of J, P and C in the production (named premise)")))
for e, nm in (("S016", "proton"), ("S017", "neutron"), ("S018", "Lambda")):
    CORRECTIONS.append(((e, "P"), dict(status="ASSUMED", strength="", quote=LAMBDAC_PARITY, source="SENTENCE p1 of the Lambda_c+ listing",
                                       note="the %s parity is defined positive by convention; sentence printed in the Lambda_c+ listing" % nm,
                                       file="rpp2026-list-lambdac-plus.pdf")))
for key, upd in CORRECTIONS:
    status[key].update(upd)
    status[key]["by"] = "reader, corrected by the session"

# A MEASURED J or P that the listing states for one charge state only: the charges it covers.
SCOPE = {"M198": {0}, "M199": {0}, "M249": {0}, "M228": {0}, "B104": {0}, "B049": {0}, "B130": {1}, "M259": {1},
         "B157": {1, 0}}

# ----- charge: measurement nodes of the listing -----
CHARGE_NODES = {
    "gamma": ["S000Q"], "e+": ["S003DQ"], "mu+": ["S004MEC"], "t": ["Q007TQ"], "p": ["S016DQ"], "pbar": ["S016DQ2"],
    "n": ["S017Q"], "nu_e": ["S066CHR"], "nubar_e": ["S066CHR"],
}
CHARGE_NODE_NOTE = {
    "e+": "measured relative to the electron: |q(e+) + q(e-)|/e",
    "mu+": "measured relative to the electron: q(mu+)/q(e-) + 1",
    "p": "measured relative to the electron: |q_p + q_e|/e",
    "pbar": "measured relative to the proton: |q(p) + q(pbar)|/e",
    "t": "the listing's t-quark electric charge measurement (value in units of e)",
    "nu_e": "the nu CHARGE node's measurements name solar and reactor neutrinos; its summary limit rests on a 'charge neutral universe' argument",
    "nubar_e": "the nu CHARGE node's measurements name solar and reactor neutrinos; its summary limit rests on a 'charge neutral universe' argument",
}


def node_quote(k):
    d = q("select description from pdgid where pdgid=?", (k,))[0][0]
    v = q("select value_text, unit_text, value_type from pdgdata where pdgid=? and edition='2026' order by sort", (k,))
    nm = q("select count(*) from pdgmeasurement where pdgid=?", (k,))[0][0]
    return "%s %s = %s %s [%s]; %d measurements" % (k, " ".join(d.split()), " ".join(v[0][0].split()) if v else "",
                                                    v[0][1] if v else "", v[0][2] if v else "", nm)


# ----- charge: a decay mode the listing reports as seen, with every product of definite charge -----
item_charge_cache = {}


def item_charges(item_id, depth=0):
    if item_id in item_charge_cache:
        return item_charge_cache[item_id]
    cs = set(c for (c,) in q("select charge from pdgparticle where pdgitem_id=?", (item_id,)) if c is not None)
    if not cs and depth < 3:
        for (t,) in q("select target_id from pdgitem_map where pdgitem_id=?", (item_id,)):
            cs |= item_charges(t, depth + 1)
    item_charge_cache[item_id] = cs
    return cs


def seen_value(k):
    """The first 2026 value of a decay node that reports the mode as seen (not 'not seen', 'possibly seen' or an upper limit)."""
    for vt, vtext, lim, unit in q("select value_type, value_text, limit_type, unit_text from pdgdata where pdgid=? and edition='2026' "
                                  "order by sort", (k,)):
        t = " ".join((vtext or "").split())
        if t in ("not seen", "possibly seen") or lim == "U":
            continue
        return "%s [%s]" % (t, vt)
    return None


def descendants(e):
    out, st = [], [e]
    while st:
        x = st.pop()
        for (k, dt) in q("select pdgid, data_type from pdgid where parent_pdgid=? order by sort", (x,)):
            out.append((k, dt))
            st.append(k)
    return out


def daughters_evidence(entry, prows):
    """{particle row id: (quote, node)} for rows whose charge is the sum of a seen decay's product charges."""
    found = {}
    rows_by_item = {p[5]: p for p in prows}
    for k, dt in descendants(entry):
        if not dt.startswith("BF"):
            continue
        sv = seen_value(k)
        if sv is None:
            continue
        dec = q("select d.pdgitem_id, d.is_outgoing, d.multiplier, i.item_type, d.name from pdgdecay d join pdgitem i "
                "on i.id=d.pdgitem_id where d.pdgid=? order by d.sort", (k,))
        inc = [x for x in dec if not x[1]]
        out = [x for x in dec if x[1]]
        if not out or len(inc) != 1:
            continue
        total, ok = 0.0, True
        for item, _, mult, itype, name in out:
            if itype in ("I", "T", "L", "B"):
                ok = False
                break
            cs = item_charges(item)
            if len(cs) != 1:
                ok = False
                break
            total += mult * next(iter(cs))
        if not ok:
            continue
        desc = " ".join(q("select description from pdgid where pdgid=?", (k,))[0][0].split())
        quote = "%s = %s [node %s]" % (desc, sv, k)
        targets = []
        if inc[0][0] in rows_by_item:
            targets = [rows_by_item[inc[0][0]]]
        else:
            targets = [p for p in prows if p[2] in ("P", "S") and p[3] is not None and abs(p[3] - total) < 1e-9]
        for p in targets:
            if p[3] is not None and abs(p[3] - total) < 1e-9 and p[0] not in found:
                found[p[0]] = (quote, k)
    return found


# ----- assemble one status row per particle row and quantity -----
entries = q("select pdgid, description from pdgid where data_type='PART' order by sort")
out_rows = []
for entry, edesc in entries:
    prows = q("select id, name, cc_type, charge, pdgid, pdgitem_id from pdgparticle where pdgid=? order by id", (entry,))
    prows = [(p[0], p[1], p[2], p[3], p[4], p[5]) for p in prows]
    plist = [(p[0], p[1], p[2], p[3], p[5]) for p in prows]
    dau = daughters_evidence(entry, [(p[0], p[1], p[2], p[3], None, p[5]) for p in prows]) if prows else {}
    rows = prows if prows else [(None, " ".join(edesc.split()), "", None, entry, None)]
    for pid, name, cc, charge, _, _ in rows:
        for qty in ("J", "P", "charge"):
            s = dict(status.get((entry, qty), dict(status="NOT-STATED", strength="", quote="", source="", note="no reader row")))
            src_file = s.pop("file", file_of.get(entry, ""))
            rec = dict(entry=entry, name=name, cc_type=cc, quantity=qty, status=s["status"], strength=s["strength"],
                       quote=s["quote"], source_file=src_file if s["quote"] else "", source_page=page_of(s["source"]) if s["quote"] else "",
                       source_place=s["source"], note=s["note"], decided_by=s["by"])
            if qty in ("J", "P") and s["status"] == "MEASURED":
                if cc == "A":
                    rec.update(status="NOT-STATED", strength="",
                               note="antiparticle row: the listing's MEASURED statement names the particle; carrying it here uses the CPT pairing (law list). Entry statement: " + s["note"])
                elif entry in SCOPE and (charge is None or int(round(charge)) not in SCOPE[entry]):
                    rec.update(status="NOT-STATED", strength="",
                               note="the listing's MEASURED statement covers the charge state(s) %s only. %s" % (sorted(SCOPE[entry]), s["note"]))
            if qty == "charge":
                if name in CHARGE_NODES:
                    rec.update(status="MEASURED", strength="", quote=" ; ".join(node_quote(k) for k in CHARGE_NODES[name]),
                               source_file=file_of.get(entry, ""), source_page="", source_place="listing measurement node",
                               note=CHARGE_NODE_NOTE.get(name, "the listing's charge measurement node"), decided_by="session (database node)")
                elif pid in dau:
                    qt, k = dau[pid]
                    rec.update(status="OBSERVED-VIA-DAUGHTERS", strength="", quote=qt, source_file=file_of.get(entry, ""),
                               source_page="", source_place="listing decay mode %s" % k,
                               note="the row's charge equals the summed charges of the products of a decay the listing reports as seen; on charge conservation (named premise)",
                               decided_by="session (database decay mode)")
                elif name == "e-":
                    rec.update(note="the unit of charge; no listing node measures it")
            out_rows.append(rec)

FIELDS = ["entry", "name", "cc_type", "quantity", "status", "strength", "quote", "source_file", "source_page", "source_place",
          "note", "decided_by"]
with io.open(os.path.join(ED2, "quantum_number_status.csv"), "w", encoding="utf-8", newline="") as fh:
    w = csv.writer(fh, lineterminator="\n")
    w.writerow(FIELDS)
    for r in out_rows:
        w.writerow([r[k] if r[k] is not None else "" for k in FIELDS])
qns_sha = hashlib.sha256(open(os.path.join(ED2, "quantum_number_status.csv"), "rb").read()).hexdigest()

# ----- the overlay -----
overlay = dict(
    edition=2,
    authority="msg_883 (30 November 2026), the author's words: \"1,2: yes\"",
    value_type_relabel={"E": dict(label="OBSERVED-as-range", cls="observed-range",
                                  note="a person's estimate over the listed analyses; the range is the band")},
    node_relabel={"Q007TP": dict(label="OBSERVED-as-evaluated", cls="evaluated (the top quark's direct measurements, OUR AVERAGE)",
                                 note="msg_883 item 2b")},
    quantum_number_status_file="quantum_number_status.csv",
    quantum_number_status_sha256=qns_sha,
    measured_label=dict(label="OBSERVED", cls="listing-measured"),
    daughters_label=dict(label="OBSERVED via daughters, on charge conservation (named premise)", cls="observed-via-daughters"),
    printed_status={e: " ; ".join(printed.get(e, [])) for e, _ in entries},
    listing_file={e: file_of.get(e, "") for e, _ in entries},
)
with io.open(os.path.join(ED2, "overlay_ed2.json"), "w", encoding="utf-8", newline="\n") as fh:
    json.dump(overlay, fh, ensure_ascii=False, indent=1, sort_keys=True)
    fh.write("\n")

c = Counter((r["quantity"], r["status"]) for r in out_rows)
print("status rows", len(out_rows))
for k in sorted(c):
    print("  %s %s %d" % (k[0], k[1], c[k]))
print("strength of MEASURED J/P:", Counter((r["quantity"], r["strength"]) for r in out_rows if r["status"] == "MEASURED" and r["quantity"] in ("J", "P")))
print("rows demoted by scope or antiparticle:", Counter(r["quantity"] for r in out_rows if r["note"].startswith(("antiparticle row", "the listing's MEASURED statement covers"))))
