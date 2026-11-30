# -*- coding: utf-8 -*-
"""Build the frozen census of every particle entry in the Particle Data Group's 2026 database file
(pdgall-2026.0.sqlite, "Review of Particle Physics", 2026 edition, licence CC BY 4.0).

Usage: python -I -B -X utf8 build_census.py <pdgall-2026.0.sqlite> <output folder> [--overlay <overlay_ed2.json>]

Edition 2 (30 November 2026, msg_883): the optional overlay relabels values from the printed 2026 Listings
(J, P and charge statuses in quantum_number_status.csv, named by the overlay with its sha256), relabels value type E
as OBSERVED-as-range, relabels the top quark's direct-measurement node, and adds the printed status and the edition 2
columns. With no overlay the outputs are byte-identical to edition 1.

Writes census.json and census.csv into the output folder and prints, as Markdown, the counts quoted in
summary.md. Reads the database read-only; contacts no outside service; the same database gives
byte-identical outputs (no clock is read).

One row per row of the database's pdgparticle table (each charge state, each listed antiparticle), one row
for a particle entry that has no pdgparticle row, and one row for each antiparticle "by convention": a
particle row whose entry lists no antiparticle row, when the row is charged or is a baryon. Rows of the last
two kinds are marked in row_origin; every field of a by-convention row is an assignment (IMPORT).

Conventions reused from build_evidence.py (the pattern sequence's evidence, III-pat): the 2026 edition's
summary values only; the value type codes of pdgdoc; the charge printed as a fraction; graviton (G033) and
axions (S029) treated as search sections; nothing rounded. The only computed fields are listed in
summary.md (charge as a fraction, the Monte Carlo number decoded into quark content, the flavour numbers
counted from that content, and the counts).
"""
import csv
import hashlib
import io
import json
import os
import re
import sqlite3
import sys
from collections import Counter, OrderedDict, defaultdict
from fractions import Fraction

EXPECTED_SHA256 = "c82dab0c0a7c5264f23508066cabb8df9eacc1dbfc83c8d20fade6053394ba8a"
EDITION = "2026"
BUILD_DATE = "2026-11-30"
DBPATH, OUT = sys.argv[1], sys.argv[2]
OVERLAY_PATH = sys.argv[4] if len(sys.argv) > 4 and sys.argv[3] == "--overlay" else None


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


OVERLAY = None
QN_STATUS = {}
if OVERLAY_PATH:
    with open(OVERLAY_PATH, encoding="utf-8") as fh:
        OVERLAY = json.load(fh)
    _qpath = os.path.join(os.path.dirname(os.path.abspath(OVERLAY_PATH)), OVERLAY["quantum_number_status_file"])
    if sha256_file(_qpath) != OVERLAY["quantum_number_status_sha256"]:
        sys.exit("quantum_number_status.csv does not match the sha256 named by the overlay")
    with open(_qpath, encoding="utf-8") as fh:
        for _r in csv.DictReader(fh):
            QN_STATUS[(_r["entry"], " ".join(_r["name"].split()), _r["quantity"])] = _r


DB_SHA = sha256_file(DBPATH)
if DB_SHA != EXPECTED_SHA256:
    sys.exit("database sha256 %s does not match the frozen %s" % (DB_SHA, EXPECTED_SHA256))
con = sqlite3.connect("file:%s?mode=ro" % DBPATH.replace("\\", "/"), uri=True)


def q(sql, args=()):
    return con.execute(sql, args).fetchall()


# ---------------------------------------------------------------------------------------------------------
# The queries. These strings are quoted verbatim in summary.md.
SQL_INFO = "select name, value from pdginfo"
SQL_DOC = "select table_name, column_name, value, indicator, description from pdgdoc"
SQL_ENTRIES = ("select pdgid, description, flags, year_added, sort from pdgid "
               "where data_type = 'PART' order by sort")
SQL_PARTICLES = ("select id, pdgid, name, cc_type, mcid, charge, quantum_i, quantum_g, quantum_j, quantum_p, quantum_c "
                 "from pdgparticle order by id")
SQL_TREE = "select pdgid, parent_pdgid, description, data_type, flags, sort from pdgid order by sort, id"
SQL_DATA = ("select pdgid, value_type, in_summary_table, confidence_level, limit_type, comment, value, value_text, "
            "error_positive, error_negative, scale_factor, unit_text from pdgdata where edition = ? "
            "order by pdgid, sort, id")
SQL_MEAS = "select pdgid, count(*) from pdgmeasurement group by pdgid"
# ---------------------------------------------------------------------------------------------------------

INFO = dict(q(SQL_INFO))
DOC = {}
for table, column, value, indicator, description in q(SQL_DOC):
    DOC[(table, column, value)] = (indicator or "", description or "")


def vt_meaning(vt):
    ind, desc = DOC.get(("PDGDATA", "VALUE_TYPE", vt), ("", ""))
    return ("%s: %s" % (ind, desc)) if ind else desc


LIMIT_MEANING = {"U": "upper limit", "L": "lower limit", "R": "range", "X": "range exclusion"}
CC_MEANING = {k: DOC.get(("PDGPARTICLE", "CC_TYPE", k), ("", ""))[1] for k in ("P", "A", "S")}
FAMILY_DB = {k: DOC.get(("PDGID", "FLAGS", k), ("", ""))[1] for k in ("L", "G", "Q", "M", "B")}

ENTRIES = q(SQL_ENTRIES)
PARTICLES = q(SQL_PARTICLES)
NODE = {}
CHILDREN = defaultdict(list)
for pdgid, parent, desc, dtype, flags, sort in q(SQL_TREE):
    NODE[pdgid] = (desc or "", dtype or "", flags or "")
    if parent:
        CHILDREN[parent].append(pdgid)
DATA = defaultdict(list)
for row in q(SQL_DATA, (EDITION,)):
    DATA[row[0]].append(row[1:])
MEAS = dict(q(SQL_MEAS))
ROWS_OF_ENTRY = defaultdict(list)
for prow in PARTICLES:
    ROWS_OF_ENTRY[prow[1]].append(prow)

SEARCH_ENTRIES = {"G033": "graviton", "S029": "axions and other very light bosons"}


def is_decay(dtype):
    return bool(dtype) and (dtype.startswith("BF") or dtype == "BR")


def walk(entry, with_decays):
    """Descendants of an entry in listing order, with depth. Decay nodes and their subtrees are skipped
    unless with_decays."""
    out = []
    stack = [(k, 0) for k in reversed(CHILDREN.get(entry, []))]
    while stack:
        k, depth = stack.pop()
        dtype = NODE[k][1]
        if is_decay(dtype) and not with_decays:
            continue
        out.append((k, depth))
        stack.extend((c, depth + 1) for c in reversed(CHILDREN.get(k, [])))
    return out


def one_line(s):
    return " ".join((s or "").split())


def frac_text(x):
    """A charge or baryon number printed as a fraction with sign; '0' for zero."""
    if x is None:
        return ""
    f = Fraction(x).limit_denominator(3)
    if f == 0:
        return "0"
    return ("+" if f > 0 else "-") + (str(abs(f.numerator)) if f.denominator == 1 else "%d/%d" % (abs(f.numerator), f.denominator))


def num(x):
    return "" if x is None else repr(x)


# ---------------------------------------------------------------------------------------------------------
# Classification by the database's family flag and, within it, by the listing's name (the census's rule).

def classify(entry, desc, flag, charge):
    d = desc.strip()
    if entry in SEARCH_ENTRIES:
        return "search entry", "search entry (%s)" % SEARCH_ENTRIES[entry]
    if flag == "L":
        return "lepton", ("neutrino" if (charge or 0) == 0 else "charged lepton")
    if flag == "G":
        return "gauge or Higgs boson", ("Higgs boson" if d == "H" else "gauge boson")
    if flag == "Q":
        return "quark", "quark"
    if flag == "M":
        if d.startswith("T_"):
            return "exotic or candidate", "tetraquark-named meson (T)"
        if d.startswith("X("):
            return "exotic or candidate", "unassigned name (X)"
        if d.startswith("D_s"):
            return "heavy meson", "charmed-strange meson"
        if d.startswith("D"):
            return "heavy meson", "charmed meson"
        if d.startswith("B_s"):
            return "heavy meson", "bottom-strange meson"
        if d.startswith("B_c"):
            return "heavy meson", "bottom-charmed meson"
        if d.startswith("B"):
            return "heavy meson", "bottom meson"
        if re.match(r"(eta_c|J/psi|psi|chi_c|h_c)", d):
            return "heavy meson", "c cbar meson"
        if re.match(r"(eta_b|Upsilon|chi_b|h_b)", d):
            return "heavy meson", "b bbar meson"
        if d.startswith("K"):
            return "light meson", "strange meson"
        return "light meson", "light unflavoured meson"
    if flag == "B":
        if d.startswith("P_"):
            return "exotic or candidate", "pentaquark-named baryon (P)"
        if "_bc" in d:
            return "baryon", "bottom-charmed baryon"
        if "_cc" in d:
            return "baryon", "doubly charmed baryon"
        if "_b" in d:
            return "baryon", "bottom baryon"
        if "_c" in d:
            return "baryon", "charmed baryon"
        if d.startswith("Delta"):
            return "baryon", "Delta baryon"
        if d in ("p", "n") or d.startswith("N("):
            return "baryon", "nucleon (N)"
        if re.match(r"(Lambda|Sigma|Xi|Omega)", d):
            return "baryon", "strange baryon"
        return "baryon", "other baryon"
    return "unclassified", ""


# ---------------------------------------------------------------------------------------------------------
# Rest energy (data type M), width (G), lifetime (T, g): the node chosen for one charge state.

RANK_TEXT = {1: "charge-specific default node", 2: "charge-specific node", 3: "default node for all charge states",
             4: "node for all charge states", 5: "charge-specific alternative or special node",
             6: "alternative or special node"}


def rank(flags, eff_charge):
    digits = [c for c in flags if c.isdigit()]
    signs = set(c for c in flags if c in "+-")
    default, alt, special = "D" in flags, "A" in flags, "s" in flags
    if digits:
        if eff_charge is None:
            return None
        d = int(digits[0])
        if abs(abs(eff_charge) - d) > 1e-9:
            return None
        if signs and eff_charge != 0 and ("+" if eff_charge > 0 else "-") not in signs:
            return None
        if default:
            return 1
        return 2 if not (alt or special) else 5
    if default:
        return 3
    return 4 if not (alt or special) else 6


def select(entry, dtypes, eff_charge, nodes):
    cands = []
    for idx, (k, depth) in enumerate(nodes):
        if NODE[k][1] not in dtypes:
            continue
        r = rank(NODE[k][2], eff_charge)
        if r is not None:
            cands.append((r, depth, idx, k))
    if not cands:
        return None
    with_value = [c for c in cands if DATA.get(c[3])]
    best = min(with_value) if with_value else min(cands)
    k = best[3]
    rows = DATA.get(k, [])
    primary = None
    if rows:
        flagged = [r for r in rows if r[1]]
        primary = flagged[0] if flagged else rows[0]
    others = [r for r in rows if r is not primary]
    return dict(node=k, rank=best[0], primary=primary, others=others)


def value_label_ed2(family, vtype, node):
    """Edition 2 (overlay): (label, class, note) or None to keep the edition 1 label."""
    nr = OVERLAY["node_relabel"].get(node)
    if nr:
        return nr["label"], nr["cls"], nr["note"]
    if family == "quark":
        return None
    vr = OVERLAY["value_type_relabel"].get(vtype)
    if vr:
        return vr["label"], vr["cls"], vr["note"]
    return None


def value_label(family, vtype):
    if family == "quark":
        return "IMPORT", "evaluation in a calculation scheme (quark entry)"
    if vtype in ("AC", "FC", "D", "DR"):
        return "OBSERVED-as-evaluated", "evaluated (the listing's average or fit of the measurements it lists)"
    if vtype in ("V", "DV"):
        return "OBSERVED-as-evaluated", "evaluated-indirect (not from a direct measurement; from measured related quantities)"
    if vtype in ("L", "OL"):
        return "OBSERVED-as-evaluated", "limit"
    if vtype == "E":
        return "IMPORT", "estimate (chosen by a person, not by a statistical procedure)"
    return "UNTRACED", "value type %s" % vtype


def value_fields(prefix, sel, family):
    f = OrderedDict()
    keys = ["node", "node_description", "selection", "value_text", "value", "error_plus", "error_minus", "unit",
            "limit_type", "confidence_level", "scale_factor", "value_type", "value_type_meaning",
            "in_summary_tables", "comment", "label", "class", "other_2026_values", "node_measurements"]
    for k in keys:
        f["%s_%s" % (prefix, k)] = ""
    if OVERLAY:
        f["%s_label_note" % prefix] = ""
    if not sel:
        f["%s_label" % prefix] = "NOT-GIVEN"
        f["%s_class" % prefix] = "no node of this kind under the entry for this charge state"
        return f
    k = sel["node"]
    f["%s_node" % prefix] = k
    f["%s_node_description" % prefix] = one_line(NODE[k][0])
    f["%s_selection" % prefix] = RANK_TEXT[sel["rank"]] + " (flags '%s')" % NODE[k][2]
    f["%s_node_measurements" % prefix] = MEAS.get(k, 0)
    p = sel["primary"]
    if p is None:
        f["%s_label" % prefix] = "NOT-GIVEN"
        f["%s_class" % prefix] = "node present, no %s summary value (measurements in the listing: %d)" % (EDITION, MEAS.get(k, 0))
        return f
    vtype, insum, cl, lim, comment, value, vtext, ep, en, sf, unit = p
    f["%s_value_text" % prefix] = one_line(vtext)
    f["%s_value" % prefix] = num(value)
    f["%s_error_plus" % prefix] = num(ep)
    f["%s_error_minus" % prefix] = num(en)
    f["%s_unit" % prefix] = unit or ""
    f["%s_limit_type" % prefix] = LIMIT_MEANING.get(lim, lim or "")
    f["%s_confidence_level" % prefix] = num(cl)
    f["%s_scale_factor" % prefix] = num(sf)
    f["%s_value_type" % prefix] = vtype or ""
    f["%s_value_type_meaning" % prefix] = vt_meaning(vtype)
    f["%s_in_summary_tables" % prefix] = "yes" if insum else "no"
    f["%s_comment" % prefix] = one_line(comment)
    label, cls = value_label(family, vtype)
    if OVERLAY:
        ed2 = value_label_ed2(family, vtype, k)
        if ed2:
            label, cls, f["%s_label_note" % prefix] = ed2
    f["%s_label" % prefix] = label
    f["%s_class" % prefix] = cls
    f["%s_other_2026_values" % prefix] = " ; ".join(
        "%s %s [%s; Summary Tables %s]" % (one_line(o[6]), o[10] or "", o[0], "yes" if o[1] else "no") for o in sel["others"])
    return f


def qn_label(v):
    if v is None or v == "":
        return "NOT-GIVEN"
    if "?" in v:
        return "NOT-MEASURED"
    return "IMPORT"


# ---------------------------------------------------------------------------------------------------------
# The Monte Carlo number decoded by the numbering scheme's convention (an assignment, IMPORT).

QNAME = {1: "d", 2: "u", 3: "s", 4: "c", 5: "b", 6: "t"}
QCHARGE = {1: Fraction(-1, 3), 2: Fraction(2, 3), 3: Fraction(-1, 3), 4: Fraction(2, 3), 5: Fraction(-1, 3), 6: Fraction(2, 3)}


def decode_mc(mcid):
    """Returns dict(kind, content, quarks, antiquarks, note) or None when there is no number."""
    if mcid is None:
        return None
    a, sign = abs(mcid), (1 if mcid > 0 else -1)
    if 1 <= a <= 6:
        return dict(kind="quark", quarks=[a] if sign > 0 else [], antiquarks=[] if sign > 0 else [a], note="")
    if 11 <= a <= 16:
        return dict(kind="lepton", quarks=[], antiquarks=[], note="lepton code: no quark content")
    if a in (21, 22, 23, 24, 25):
        return dict(kind="boson", quarks=[], antiquarks=[], note="gauge or Higgs boson code: no quark content")
    if a in (130, 310):
        return dict(kind="special", quarks=None, antiquarks=None,
                    note="special code %d (K-long or K-short): not a definite flavour content in the scheme" % a)
    nq3, nq2, nq1 = (a // 10) % 10, (a // 100) % 10, (a // 1000) % 10
    if nq1 == 0 and nq2 > 0 and nq3 > 0:
        if nq2 == nq3:
            return dict(kind="meson", quarks=[nq2], antiquarks=[nq3],
                        note="quark and antiquark digits equal: the scheme's label of a flavour-neutral state")
        quark, anti = (nq2, nq3) if nq2 % 2 == 0 else (nq3, nq2)
        if sign < 0:
            quark, anti = anti, quark
        return dict(kind="meson", quarks=[quark], antiquarks=[anti], note="")
    if nq1 > 0 and nq2 > 0 and nq3 > 0:
        qs = [nq1, nq2, nq3]
        return dict(kind="baryon", quarks=qs if sign > 0 else [], antiquarks=[] if sign > 0 else qs, note="")
    return dict(kind="undecoded", quarks=None, antiquarks=None, note="code %d not decoded by the census" % mcid)


def flavour_fields(dec):
    f = OrderedDict((k, "") for k in ("quark_content", "quark_content_note", "strangeness_S", "charm_C",
                                       "bottomness_B", "topness_T", "flavour_label", "flavour_source",
                                       "mc_charge_check", "mc_baryon_number"))
    if dec is None:
        f["flavour_label"] = "NOT-GIVEN"
        f["flavour_source"] = "no Monte Carlo number in the database"
        return f, None, None
    f["quark_content_note"] = dec["note"]
    f["flavour_source"] = "decoded from the Monte Carlo number by the numbering scheme's convention"
    if dec["quarks"] is None:
        f["flavour_label"] = "NOT-GIVEN"
        return f, None, None
    qs, aqs = dec["quarks"], dec["antiquarks"]
    f["quark_content"] = " ".join([QNAME[x] for x in qs] + [QNAME[x] + "bar" for x in aqs])
    n = Counter(qs)
    nb = Counter(aqs)
    f["strangeness_S"] = str(-(n[3] - nb[3]))
    f["charm_C"] = str(n[4] - nb[4])
    f["bottomness_B"] = str(-(n[5] - nb[5]))
    f["topness_T"] = str(n[6] - nb[6])
    f["flavour_label"] = "IMPORT"
    charge = sum(QCHARGE[x] for x in qs) - sum(QCHARGE[x] for x in aqs)
    bnum = Fraction(len(qs) - len(aqs), 3)
    f["mc_baryon_number"] = frac_text(bnum)
    return f, charge, bnum


# ---------------------------------------------------------------------------------------------------------
# Property nodes that bear on charge or spin (pointers only; found by a text search of the descriptions).

RE_CHARGE = re.compile(r"(?i)(\bCHARGE\b(?! RADIUS| ASYMMETRY|-TO-MASS)|\|q[_(]|electric charge)")
RE_SPIN = re.compile(r"(?i)\bspin\b")
RE_SPIN_NOT = re.compile(r"(?i)polariz|correlation|dependent")


def pointer(k):
    rows = DATA.get(k, [])
    if rows:
        r = rows[0]
        return "%s %s = %s %s [%s]" % (k, one_line(NODE[k][0]), one_line(r[6]), r[10] or "", r[0])
    return "%s %s (no %s summary value; measurements %d)" % (k, one_line(NODE[k][0]), EDITION, MEAS.get(k, 0))


# ---------------------------------------------------------------------------------------------------------
# Decay-mode parents: the particle each decay node of an entry names (for the oddity check).

RE_NAME = re.compile(r"^[A-Za-z][A-Za-z0-9_^*'/]*(\([^()]*\))?[A-Za-z0-9_^*'/]*[+\-0]*$")


def norm(name):
    s = (name or "").replace("()", "").replace(" ", "").replace("^*", "*").replace("^'", "'")
    return re.sub(r"(\+\+|\+-|--|\+|-|0)$", "", s) if not s.endswith(")") else s


def decay_parents(entry):
    """The particle names that head the branching-fraction nodes ('X --> ...') of an entry."""
    names = Counter()
    for k, depth in walk(entry, True):
        desc, dtype, flags = NODE[k]
        if not dtype.startswith("BF") or "-->" not in desc:
            continue
        head = desc.split("-->")[0].strip()
        if RE_NAME.match(head):
            names[head] += 1
    return names


# ---------------------------------------------------------------------------------------------------------

def charge_suffix(desc):
    m = re.search(r"\)(\+\+|\+-|\+|0|--|-)\s*$", desc)
    return m.group(1) if m else None


SUFFIX_CHARGES = {"++": {2}, "+": {1}, "0": {0}, "-": {-1}, "--": {-2}, "+-": {1, -1}}

rows_out = []
name_count = Counter(p[2] for p in PARTICLES)
name_entries = defaultdict(list)
for p in PARTICLES:
    name_entries[p[2]].append(p[1])


def build_row(entry, edesc, eflag, eyear, esort, prow, origin, base_prow=None):
    """prow: (id, pdgid, name, cc, mcid, charge, I, G, J, P, C) or None. base_prow: the particle row a
    by-convention antiparticle is made from."""
    nodes = walk(entry, False)
    allnodes = walk(entry, True)
    r = OrderedDict()
    r["census_id"] = ""
    r["row_origin"] = origin
    r["entry"] = entry
    r["entry_description"] = edesc
    r["entry_sort"] = esort
    r["entry_year_added"] = "" if eyear is None else eyear
    r["family_db_flag"] = eflag
    r["family_db"] = FAMILY_DB.get(eflag, "")
    if origin == "database":
        pid, _, name, cc, mcid, charge, qi, qg, qj, qp, qc = prow
    elif origin == "census: entry without a particle row":
        pid, name, cc, mcid, charge, qi, qg, qj, qp, qc = None, edesc, "", None, None, None, None, None, None, None
    else:
        bid, _, bname, bcc, bmcid, bcharge, qi, qg, qj, qp, qc = base_prow
        pid, name, cc, mcid = None, "anti(%s)" % bname, "A", None
        charge = -bcharge if bcharge is not None else None
    family, subfamily = classify(entry, edesc, eflag, charge)
    if origin.startswith("census: antiparticle"):
        fermion = eflag in ("B", "L", "Q") or (qj or "").endswith("/2")
        if fermion and qp in ("+", "-"):
            qp = "-" if qp == "+" else "+"
    r["family"] = family
    r["subfamily"] = subfamily
    r["family_label"] = "IMPORT"
    r["particle_row_id"] = "" if pid is None else pid
    r["name"] = name
    r["mc_number"] = "" if mcid is None else mcid
    r["cc_type"] = cc or ""
    r["cc_type_meaning"] = CC_MEANING.get(cc, "") if cc else ""
    r["charge"] = num(charge)
    r["charge_text"] = frac_text(charge)
    r["charge_label"] = "IMPORT" if charge is not None else "NOT-GIVEN"
    for key, v in (("I", qi), ("G", qg), ("J", qj), ("P", qp), ("C", qc)):
        r[key] = v or ""
        r["%s_label" % key] = qn_label(v)
    # Baryon and lepton numbers from the database's family flag (an assignment).
    sign = -1 if cc == "A" else 1
    if eflag == "B":
        bnum = Fraction(sign)
    elif eflag == "Q":
        bnum = Fraction(sign, 3)
    else:
        bnum = Fraction(0)
    r["baryon_number"] = frac_text(bnum)
    r["baryon_number_label"] = "IMPORT"
    r["baryon_number_source"] = "the database's family flag (%s) with the row's cc_type" % FAMILY_DB.get(eflag, eflag)
    if eflag == "L":
        lsign = (1 if mcid > 0 else -1) if mcid is not None else sign
        lnum = lsign
        lflav = {11: "e", 12: "e", 13: "mu", 14: "mu", 15: "tau", 16: "tau"}.get(abs(mcid) if mcid else 0, "")
    else:
        lnum, lflav = 0, ""
    r["lepton_number"] = str(lnum) if lnum <= 0 else "+%d" % lnum
    r["lepton_flavour"] = lflav
    r["lepton_number_label"] = "IMPORT"
    dec = decode_mc(mcid)
    ff, mc_charge, mc_bnum = flavour_fields(dec)
    if dec is not None and dec["kind"] in ("lepton", "boson"):
        for k in ("strangeness_S", "charm_C", "bottomness_B", "topness_T"):
            ff[k] = "0"
        ff["flavour_label"] = "IMPORT"
    if mc_charge is not None and charge is not None and dec["kind"] in ("quark", "meson", "baryon"):
        ff["mc_charge_check"] = "agrees" if abs(float(mc_charge) - charge) < 1e-9 else "DISAGREES (decoded %s)" % frac_text(mc_charge)
    r.update(ff)
    eff = None if charge is None else (charge if cc in ("P", "S") else -charge)
    for prefix, dtypes in (("rest_energy", ("M",)), ("width", ("G",)), ("lifetime", ("T", "g"))):
        r.update(value_fields(prefix, select(entry, dtypes, eff, nodes), family))
    # Entry-level counts and status.
    ids = [entry] + [k for k, _ in allnodes]
    nvals = sum(len(DATA.get(k, [])) for k in ids)
    nvals_st = sum(1 for k in ids for v in DATA.get(k, []) if v[1])
    nmeas = sum(MEAS.get(k, 0) for k in ids)
    r["entry_2026_values"] = nvals
    r["entry_2026_values_in_summary_tables"] = nvals_st
    r["entry_measurements"] = nmeas
    if r["rest_energy_value_text"]:
        kind = "rest energy given only as a limit" if r["rest_energy_limit_type"] in ("upper limit", "lower limit") else "rest-energy summary value"
        status = "%s, Summary Tables flag %s" % (kind, "set" if r["rest_energy_in_summary_tables"] == "yes" else "not set")
    elif nvals:
        status = "2026 summary values, none for the rest energy of this charge state"
    elif nmeas:
        status = "measurements only, no 2026 summary value"
    else:
        status = "no 2026 summary value, no measurement"
    r["db_status"] = status
    cp = [pointer(k) for k, _ in nodes if RE_CHARGE.search(NODE[k][0])]
    sp = [pointer(k) for k, _ in nodes if RE_SPIN.search(NODE[k][0]) and not RE_SPIN_NOT.search(NODE[k][0])]
    r["charge_property_nodes"] = " ; ".join(cp)
    r["spin_property_nodes"] = " ; ".join(sp)
    r["property_nodes_label"] = "OBSERVED-as-evaluated where a value is given" if (cp or sp) else ""
    # Oddities.
    odd = []
    if origin == "database":
        if cc == "S" and charge not in (None, 0):
            odd.append("cc_type S (self-conjugate state) on a charged row")
        suf = charge_suffix(edesc)
        if suf and charge is not None:
            allowed = SUFFIX_CHARGES[suf] if cc in ("P", "S") else {-c for c in SUFFIX_CHARGES[suf]}
            if int(round(charge)) not in allowed:
                odd.append("row charge %s differs from the charge in the entry name '%s'" % (frac_text(charge), edesc))
        if name_count[name] > 1:
            odd.append("row name '%s' appears in entries %s" % (name, ", ".join(sorted(set(name_entries[name])))))
        if name != name.strip() or edesc != edesc.strip():
            odd.append("leading or trailing space in the entry or row name")
        if (subfamily == "light unflavoured meson" and qi == "0" and charge not in (None, 0)):
            odd.append("isospin 0 listed on a charged row")
        if ff["mc_charge_check"].startswith("DISAGREES"):
            odd.append("charge decoded from the MC number disagrees with the row charge")
        if mc_bnum is not None and mc_bnum != bnum:
            odd.append("baryon number decoded from the MC number (%s) differs from the family flag's (%s)" % (frac_text(mc_bnum), frac_text(bnum)))
        rows_here = ROWS_OF_ENTRY[entry]
        if cc == "P" and not any(x[3] == "A" for x in rows_here) and charge == 0 and eflag != "B" and entry not in SEARCH_ENTRIES:
            odd.append("neutral particle row with no antiparticle row; the database does not say whether it is its own antiparticle")
    if origin == "census: entry without a particle row":
        odd.append("particle entry (data type PART) with no row in pdgparticle")
    parents = decay_parents(entry)
    known = {norm(edesc)} | {norm(x[2]) for x in ROWS_OF_ENTRY[entry]}
    foreign = sorted(h for h in parents if norm(h) not in known and not any(norm(h).startswith(k) or k.startswith(norm(h)) for k in known if k))
    if foreign and origin == "database":
        odd.append("branching-fraction nodes of this entry are headed by another name: %s (often an older name of the "
                   "same state)" % ", ".join("'%s'" % h for h in foreign))
    r["oddities"] = " ; ".join(odd)
    if OVERLAY:
        add_ed2_columns(r, entry, origin)
    return r


def add_ed2_columns(r, entry, origin):
    """Edition 2: the printed status, the listing file, and the J, P and charge statuses read from the printed
    Listings (quantum_number_status.csv). A MEASURED status makes the label OBSERVED (class listing-measured); a charge
    observed via a seen decay gets the daughters label. Every other label is kept."""
    r["printed_status"] = OVERLAY["printed_status"].get(entry, "")
    r["listing_file"] = OVERLAY["listing_file"].get(entry, "")
    for qty, lab in (("J", "J_label"), ("P", "P_label"), ("charge", "charge_label")):
        st = QN_STATUS.get((entry, " ".join(r["name"].split()), qty)) if origin != "census: antiparticle by convention" else None
        r["%s_status" % qty] = st["status"] if st else ""
        r["%s_status_strength" % qty] = st["strength"] if st else ""
        r["%s_status_quote" % qty] = st["quote"] if st else ""
        r["%s_status_source" % qty] = ("%s %s" % (st["source_file"], st["source_place"])).strip() if st and st["quote"] else ""
        r["%s_status_note" % qty] = st["note"] if st else ("census-made row: keeps its label" if origin.startswith("census: antiparticle") else "")
        cls = "assignment" if r[lab] == "IMPORT" else ""
        if st and st["status"] == "MEASURED":
            r[lab] = OVERLAY["measured_label"]["label"]
            cls = OVERLAY["measured_label"]["cls"]
        elif st and st["status"] == "OBSERVED-VIA-DAUGHTERS":
            r[lab] = OVERLAY["daughters_label"]["label"]
            cls = OVERLAY["daughters_label"]["cls"]
        r["%s_class" % qty] = cls


for entry, edesc, eflag, eyear, esort in ENTRIES:
    prows = ROWS_OF_ENTRY.get(entry, [])
    if not prows:
        rows_out.append(build_row(entry, edesc, eflag, eyear, esort, None, "census: entry without a particle row"))
        continue
    has_anti = any(p[3] == "A" for p in prows)
    for p in prows:
        rows_out.append(build_row(entry, edesc, eflag, eyear, esort, p, "database"))
        if (not has_anti and p[3] == "P" and entry not in SEARCH_ENTRIES
                and ((p[5] or 0) != 0 or eflag == "B")):
            rows_out.append(build_row(entry, edesc, eflag, eyear, esort, None, "census: antiparticle by convention", base_prow=p))

for i, r in enumerate(rows_out, start=1):
    r["census_id"] = "CEN-%04d" % i

# ---------------------------------------------------------------------------------------------------------
# Field definitions and label rules (written into census.json).

LABEL_RULES = OrderedDict([
    ("OBSERVED-as-evaluated", "a 2026 summary value of the listing whose value type is AC or FC (OUR AVERAGE, OUR FIT), "
                              "D or DR, V or DV (OUR EVALUATION, from measured related quantities), L or OL (a limit); "
                              "the value is the listing's reduction of the measurements it lists, not an instrument reading"),
    ("IMPORT", "an assignment or attribution: every quantum number and charge the database gives as an attribute of a "
               "particle row (the file gives no value type, measurement or note saying whether it was measured); "
               "baryon and lepton numbers from the family flag; quark content and flavour numbers decoded from the "
               "Monte Carlo number; the family and subfamily; a value of type E (OUR ESTIMATE, chosen by a person); every "
               "value of a quark entry (an evaluation in a calculation scheme, as the III-pat sources.md says); every "
               "field of a census-made row"),
    ("NOT-MEASURED", "the listing's own '?' in the quantum number"),
    ("NOT-GIVEN", "the database gives nothing for this field"),
    ("UNTRACED", "a value type the census does not recognise (none occur in this build)"),
])

META = OrderedDict([
    ("title", "Census of every particle entry in the Particle Data Group's 2026 database"),
    ("source", "Particle Data Group, \"Review of Particle Physics\", %s edition; database file pdgall-2026.0.sqlite" % INFO.get("edition", "")),
    ("database_sha256", DB_SHA),
    ("database_bytes", os.path.getsize(DBPATH)),
    ("data_release", INFO.get("data_release_timestamp", "")),
    ("schema_version", INFO.get("schema_version", "")),
    ("citation", one_line(INFO.get("citation", ""))),
    ("licence", INFO.get("license", "")),
    ("edition_of_values", EDITION),
    ("built", "%s by build_census.py (a Claude agent; data task, no physics)" % BUILD_DATE),
    ("rows", len(rows_out)),
    ("label_rules", LABEL_RULES),
    ("status_note", "The database file carries no printed status mark (the baryon star rating, the meson bullet, "
                    "'needs confirmation', 'omitted from summary table'). db_status is built from database fields only: "
                    "whether the charge state has a 2026 rest-energy summary value, a limit, other 2026 values, or "
                    "measurements only; and the value's in_summary_table flag."),
])

if OVERLAY:
    META["edition"] = 2
    META["overlay"] = OrderedDict([("file", os.path.basename(OVERLAY_PATH)), ("sha256", sha256_file(OVERLAY_PATH)),
                                   ("authority", OVERLAY["authority"]),
                                   ("quantum_number_status_file", OVERLAY["quantum_number_status_file"]),
                                   ("quantum_number_status_sha256", OVERLAY["quantum_number_status_sha256"])])
    META["label_rules_ed2"] = OrderedDict([
        ("OBSERVED", "J, P or charge where the printed 2026 Listing measures it (status MEASURED in "
                     "quantum_number_status.csv, with its quote): class listing-measured. Antiparticle rows keep their label "
                     "when the listing's sentence names the particle; a measurement stated for one charge state applies to that "
                     "row only"),
        ("OBSERVED via daughters, on charge conservation (named premise)",
         "a charge equal to the summed charges of the products of a decay the listing reports as seen, every product of "
         "definite charge: class observed-via-daughters"),
        ("OBSERVED-as-range", "every value of value type E outside the quark entries: class observed-range; the range is "
                              "the band; note: a person's estimate over the listed analyses"),
        ("OBSERVED-as-evaluated (Q007TP)", "the top quark's direct-measurement rest energy (OUR AVERAGE); every other "
                                           "quark value stays IMPORT"),
        ("unchanged", "every other label keeps its edition 1 value"),
    ])
    META["status_note"] = META["status_note"] + (" Edition 2 adds printed_status, read from the header of each printed "
                                                 "2026 Listing (the baryon star rating, OMITTED FROM SUMMARY TABLE, NEEDS "
                                                 "CONFIRMATION); an empty value means no mark is printed in the header.")

os.makedirs(OUT, exist_ok=True)
with io.open(os.path.join(OUT, "census.json"), "w", encoding="utf-8", newline="\n") as fh:
    json.dump(OrderedDict([("meta", META), ("rows", rows_out)]), fh, ensure_ascii=False, indent=1)
    fh.write("\n")
with io.open(os.path.join(OUT, "census.csv"), "w", encoding="utf-8", newline="") as fh:
    w = csv.writer(fh, lineterminator="\n")
    w.writerow(list(rows_out[0].keys()))
    for r in rows_out:
        w.writerow([r[k] for k in rows_out[0].keys()])

# ---------------------------------------------------------------------------------------------------------
# Counts for summary.md, printed as Markdown.

P = print
db_rows = [r for r in rows_out if r["row_origin"] == "database"]
P("## Totals\n")
P("- particle entries (data type PART): %d" % len(ENTRIES))
P("- pdgparticle rows: %d" % len(PARTICLES))
P("- census rows: %d" % len(rows_out))
for k, v in Counter(r["row_origin"] for r in rows_out).most_common():
    P("  - %s: %d" % (k, v))
P("- cc_type of the database rows: %s" % ", ".join("%s %d" % kv for kv in sorted(Counter(r["cc_type"] for r in db_rows).items())))

FAM_ORDER = ["lepton", "gauge or Higgs boson", "quark", "light meson", "heavy meson", "baryon", "exotic or candidate", "search entry"]
P("\n## Rows and entries by family\n")
P("| Family | Entries | Database rows | Census-made rows | All rows |")
P("|---|---|---|---|---|")
for fam in FAM_ORDER:
    rs = [r for r in rows_out if r["family"] == fam]
    P("| %s | %d | %d | %d | %d |" % (fam, len(set(r["entry"] for r in rs)),
                                     sum(1 for r in rs if r["row_origin"] == "database"),
                                     sum(1 for r in rs if r["row_origin"] != "database"), len(rs)))
P("| total | %d | %d | %d | %d |" % (len(set(r["entry"] for r in rows_out)), len(db_rows), len(rows_out) - len(db_rows), len(rows_out)))

P("\n## Rows by subfamily\n")
P("| Family | Subfamily | Entries | All rows |")
P("|---|---|---|---|")
for fam in FAM_ORDER:
    for sub in sorted(set(r["subfamily"] for r in rows_out if r["family"] == fam)):
        rs = [r for r in rows_out if r["family"] == fam and r["subfamily"] == sub]
        P("| %s | %s | %d | %d |" % (fam, sub, len(set(r["entry"] for r in rs)), len(rs)))

STATUSES = sorted(set(r["db_status"] for r in rows_out))
P("\n## Rows by family and db_status (all census rows)\n")
P("| Family | " + " | ".join(STATUSES) + " |")
P("|---|" + "---|" * len(STATUSES))
for fam in FAM_ORDER:
    P("| %s | " % fam + " | ".join(str(sum(1 for r in rows_out if r["family"] == fam and r["db_status"] == s)) for s in STATUSES) + " |")
P("| total | " + " | ".join(str(sum(1 for r in rows_out if r["db_status"] == s)) for s in STATUSES) + " |")

P("\n## Entries by family and status of the entry (the entry counted once, by its best charge state)\n")
ORDER_S = {s: i for i, s in enumerate(["rest-energy summary value, Summary Tables flag set",
                                        "rest-energy summary value, Summary Tables flag not set",
                                        "rest energy given only as a limit, Summary Tables flag set",
                                        "rest energy given only as a limit, Summary Tables flag not set",
                                        "2026 summary values, none for the rest energy of this charge state",
                                        "measurements only, no 2026 summary value",
                                        "no 2026 summary value, no measurement"])}
best = {}
for r in rows_out:
    s = r["db_status"]
    if r["entry"] not in best or ORDER_S[s] < ORDER_S[best[r["entry"]][1]]:
        best[r["entry"]] = (r["family"], s)
P("| Family | " + " | ".join(STATUSES) + " |")
P("|---|" + "---|" * len(STATUSES))
for fam in FAM_ORDER:
    P("| %s | " % fam + " | ".join(str(sum(1 for f, s2 in best.values() if f == fam and s2 == s)) for s in STATUSES) + " |")
P("| total | " + " | ".join(str(sum(1 for f, s2 in best.values() if s2 == s)) for s in STATUSES) + " |")


def definite(v):
    return bool(re.match(r"^\d+(/2)?$", v or ""))


def combos(rows):
    return Counter((r["charge_text"], r["J"] or "(none)", r["P"] or "(none)", r["baryon_number"]) for r in rows)


obs = [r for r in db_rows if r["family"] != "search entry"]
obs_ps = [r for r in obs if r["cc_type"] in ("P", "S")]
c_all = combos(obs)
c_def = combos([r for r in obs if definite(r["J"]) and r["P"] in ("+", "-")])
c_ps = combos(obs_ps)
c_ps_def = combos([r for r in obs_ps if definite(r["J"]) and r["P"] in ("+", "-")])
c_with_made = combos([r for r in rows_out if r["family"] != "search entry" and r["row_origin"] != "census: entry without a particle row"])
P("\n## Distinct (charge, J, P, baryon number) combinations\n")
P("- database rows, search entries left out (%d rows): %d distinct combinations, counting '?' and an empty field as values" % (len(obs), len(c_all)))
P("- of those rows, the %d with a definite J (an integer or half-integer, no '?') and a definite P (+ or -): %d distinct combinations"
  % (sum(c_def.values()), len(c_def)))
P("- particle-state rows only (cc_type P or S, %d rows): %d distinct combinations; the %d of them with definite J and P: %d distinct combinations"
  % (len(obs_ps), len(c_ps), sum(c_ps_def.values()), len(c_ps_def)))
P("- with the census-made antiparticle rows added (%d rows): %d distinct combinations" % (sum(c_with_made.values()), len(c_with_made)))
P("\nThe %d combinations with definite J and P among the particle-state rows (cc_type P or S), with the number of rows "
  "and up to four row names. The antiparticle rows (cc_type A) carry the opposite charge and baryon number, the same J, "
  "and, for the fermions, the opposite P; the full list is in census.csv.\n" % len(c_ps_def))
P("| Charge | J | P | Baryon number | Rows | Examples |")
P("|---|---|---|---|---|---|")


def fkey(t):
    return Fraction(t.replace("+", "")) if t not in ("0", "") else Fraction(0)


ex = defaultdict(list)
for r in obs_ps:
    if definite(r["J"]) and r["P"] in ("+", "-"):
        ex[(r["charge_text"], r["J"], r["P"], r["baryon_number"])].append(r["name"])
for key in sorted(c_ps_def, key=lambda k: (fkey(k[3]), fkey(k[0]), Fraction(k[1]), k[2])):
    P("| %s | %s | %s | %s | %d | %s |" % (key[0], key[1], key[2], key[3], c_ps_def[key], ", ".join(ex[key][:4])))

P("\n## Quantities missing, by family (all census rows)\n")
P("Counts of rows. NOT-GIVEN: the database gives nothing. '?': the listing's own mark for a value not measured. "
  "For rest energy, width and lifetime: rows with no 2026 summary value for that charge state.\n")
QS = ["charge", "I", "G", "J", "P", "C"]
P("| Family | Rows | " + " | ".join("%s not given | %s '?'" % (x, x) for x in QS[1:]) + " | charge not given | MC number not given | flavour not decoded | rest energy none | width none | lifetime none | width and lifetime both none |")
P("|---|---|" + "---|---|" * (len(QS) - 1) + "---|---|---|---|---|---|---|")
for fam in FAM_ORDER:
    rs = [r for r in rows_out if r["family"] == fam]
    cells = []
    for x in QS[1:]:
        cells.append(str(sum(1 for r in rs if r["%s_label" % x] == "NOT-GIVEN")))
        cells.append(str(sum(1 for r in rs if r["%s_label" % x] == "NOT-MEASURED")))
    cells.append(str(sum(1 for r in rs if r["charge_label"] == "NOT-GIVEN")))
    cells.append(str(sum(1 for r in rs if r["mc_number"] == "")))
    cells.append(str(sum(1 for r in rs if r["flavour_label"] != "IMPORT")))
    cells.append(str(sum(1 for r in rs if not r["rest_energy_value_text"])))
    cells.append(str(sum(1 for r in rs if not r["width_value_text"])))
    cells.append(str(sum(1 for r in rs if not r["lifetime_value_text"])))
    cells.append(str(sum(1 for r in rs if not r["width_value_text"] and not r["lifetime_value_text"])))
    P("| %s | %d | " % (fam, len(rs)) + " | ".join(cells) + " |")

P("\n## Labels of the values (all census rows)\n")
LABEL_COLS = ["OBSERVED-as-evaluated", "IMPORT", "NOT-MEASURED", "NOT-GIVEN", "UNTRACED"]
if OVERLAY:
    LABEL_COLS = ["OBSERVED", "OBSERVED via daughters, on charge conservation (named premise)", "OBSERVED-as-evaluated",
                  "OBSERVED-as-range"] + LABEL_COLS[1:]
P("| Quantity | " + " | ".join(LABEL_COLS) + " |")
P("|---|" + "---|" * len(LABEL_COLS))
for key in ["charge_label", "I_label", "G_label", "J_label", "P_label", "C_label", "baryon_number_label", "lepton_number_label",
            "flavour_label", "family_label", "rest_energy_label", "width_label", "lifetime_label"]:
    c = Counter(r[key] for r in rows_out)
    P("| %s | " % key.replace("_label", "") + " | ".join(str(c.get(x, 0)) for x in LABEL_COLS) + " |")
if OVERLAY:
    P("\n## Edition 2: statuses read from the printed Listings (census rows)\n")
    for qty in ("J", "P", "charge"):
        c = Counter(r["%s_status" % qty] or "(census-made row)" for r in rows_out)
        P("- %s: %s" % (qty, ", ".join("%s %d" % kv for kv in sorted(c.items()))))
    P("\n| Family | J OBSERVED | P OBSERVED | charge OBSERVED | charge via daughters | rest energy OBSERVED-as-range | width OBSERVED-as-range |")
    P("|---|---|---|---|---|---|---|")
    for fam in FAM_ORDER:
        rs = [r for r in rows_out if r["family"] == fam]
        P("| %s | %d | %d | %d | %d | %d | %d |" % (fam, sum(r["J_label"] == "OBSERVED" for r in rs), sum(r["P_label"] == "OBSERVED" for r in rs),
                                                sum(r["charge_label"] == "OBSERVED" for r in rs),
                                                sum(r["charge_label"].startswith("OBSERVED via") for r in rs),
                                                sum(r["rest_energy_label"] == "OBSERVED-as-range" for r in rs),
                                                sum(r["width_label"] == "OBSERVED-as-range" for r in rs)))
    P("\n- printed status by family (entries):")
    for fam in FAM_ORDER:
        ents = {}
        for r in rows_out:
            if r["family"] == fam:
                ents[r["entry"]] = r["printed_status"] or "(no mark printed in the header)"
        P("  - %s: %s" % (fam, ", ".join("%s %d" % kv for kv in sorted(Counter(ents.values()).items()))))

P("\n## Value types of the rest energy, width and lifetime chosen (all census rows)\n")
for prefix in ("rest_energy", "width", "lifetime"):
    c = Counter(r["%s_value_type" % prefix] or "(none)" for r in rows_out)
    P("- %s: %s" % (prefix, ", ".join("%s %d" % kv for kv in sorted(c.items()))))
    c = Counter(r["%s_unit" % prefix] or "(none)" for r in rows_out)
    P("  - units: %s" % ", ".join("%s %d" % kv for kv in sorted(c.items())))
    c = Counter(r["%s_selection" % prefix].split(" (flags")[0] or "(none)" for r in rows_out)
    P("  - node chosen: %s" % ", ".join("%s %d" % kv for kv in sorted(c.items())))
    c = Counter(r["%s_in_summary_tables" % prefix] or "(none)" for r in rows_out)
    P("  - Summary Tables flag of the chosen value: %s" % ", ".join("%s %d" % kv for kv in sorted(c.items())))

P("\n## Monte Carlo decoding check\n")
c = Counter(r["mc_charge_check"] or "(not decoded)" for r in rows_out)
P("- charge from the decoded quark content against the row charge: %s" % ", ".join("%s %d" % kv for kv in sorted(c.items())))
c = Counter(r["quark_content_note"] for r in rows_out if r["quark_content_note"])
for k, v in sorted(c.items()):
    P("- note '%s': %d rows" % (k, v))

P("\n## Rows with oddities\n")
for r in rows_out:
    if r["oddities"]:
        P("- %s %s (%s): %s" % (r["census_id"], r["name"], r["entry"], r["oddities"]))

P("\n## Pointer nodes on charge and spin\n")
seen = set()
for r in rows_out:
    for k in ("charge_property_nodes", "spin_property_nodes"):
        if r[k] and (r["entry"], k) not in seen:
            seen.add((r["entry"], k))
            P("- %s %s: %s" % (r["entry"], k.replace("_property_nodes", ""), r[k]))

P("\n## Entry year_added\n")
P("- entries with year_added given: %d of %d" % (sum(1 for e in ENTRIES if e[3] is not None), len(ENTRIES)))
P("\n## Particle entries without a pdgparticle row\n")
for r in rows_out:
    if r["row_origin"] == "census: entry without a particle row":
        P("- %s %s" % (r["entry"], r["entry_description"]))
P("\n## Census-made antiparticle rows\n")
P(", ".join(r["name"] for r in rows_out if r["row_origin"] == "census: antiparticle by convention"))
P("\nfiles: census.json %d bytes, census.csv %d bytes" % (os.path.getsize(os.path.join(OUT, "census.json")),
                                                        os.path.getsize(os.path.join(OUT, "census.csv"))))
