# -*- coding: utf-8 -*-
"""QS-02B: write quarks/reports/observations.json, evidence edition 1 (the census of every observation on file).

Not physics: an inventory. It reads, and changes nothing in,
  * the appendix census quarks/reports/QS-02B/census_appendices.json (the evidence sections of the six quark
    appendices, the hadron roster's qualifications and III-AM's searches, transcribed by a Claude agent of
    this unit with their labels as the passages print them);
  * the roster table and the edition-1 rows of quarks/Quarks/Core/Evidence.lean (Row.rosterQ and the
    classifications, the measured spins, the meson windows, the anchors), read by regular expressions so that
    the Lean data and the ledger cannot drift apart;
  * the frozen evidence bundle III-pat (the MANIFEST's sha256 are checked first): every listing entry of the
    properties, decay, search and neutrino extracts, every particle row of the summary and of the wider list,
    every table row of the three primary calibration series, every block of the gravity tests and every
    point of the R-ratio compilation.

Run: python -I -B quarks/reports/QS-02B/make_observations.py  (from the patterns project root)
"""
import hashlib
import json
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
Q = os.path.join(ROOT, "quarks")
BUNDLE = r"<working folder>\PHYSICS_SPRINT_ONE_v0.1\wp47_four_part_sequence\scratchpad_copy\fourparts\companion\PAT\evidence\III-pat"
OUT = os.path.join(Q, "reports", "observations.json")

PDG_PUB = "Particle Data Group, Review of Particle Physics, 2026 edition (Int. J. Mod. Phys. A 41, 2630011 (2026)); database pdgall-2026.0.sqlite, sha256 c82dab0c0a7c5264f23508066cabb8df9eacc1dbfc83c8d20fade6053394ba8a"
PDG_ED = "2026 edition, data release 2026-05-30 13:41:24 PDT, schema 0.3"
NOT_SORTED = ("not yet sorted: the bundle's sources.md says the entries have not been sorted by whether quantum "
              "electrodynamics or general relativity enters their reduction (comparison); the anchor contract is "
              "applied entry by entry before any anchor use (QS-01_plan.md section 7, step 2)")


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def manifest():
    files = {}
    for line in open(os.path.join(BUNDLE, "MANIFEST.txt"), encoding="utf-8"):
        p = [x.strip() for x in line.split("|")]
        if len(p) >= 3 and p[2].startswith("sha256 ") and not p[0].startswith("database"):
            files[p[0]] = p[2].split()[1]
    bad = [f for f, h in files.items() if sha(os.path.join(BUNDLE, f)) != h]
    if bad:
        sys.exit("bundle file changed against MANIFEST.txt: %s" % bad)
    return files


VALUE_TYPE_CLASS = {"AC": "reduction", "FC": "evaluated", "V": "evaluated", "E": "estimate", "L": "reduction",
                    "D": "reduction", "A": "reduction", "F": "evaluated"}


def value_class(vt, comparison=False):
    if comparison:
        return "evaluated"
    return VALUE_TYPE_CLASS.get(vt, "reduction")


def listing_rows(fname, rows, series):
    """Every '#### ' or '##### ' listing entry of a properties, search or neutrino extract."""
    path = os.path.join(BUNDLE, fname)
    lines = open(path, encoding="utf-8").read().split("\n")
    particle = ""
    quark = fname == "properties_quarks.md"
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith("## "):
            particle = ln[3:].strip()
        m = re.match(r"^#{4,5} (\S+) · (.*)$", ln)
        if m:
            code, desc = m.group(1), m.group(2)
            summ, vt, nmeas = "", "", 0
            j = i + 1
            while j < len(lines) and not re.match(r"^#{2,5} ", lines[j]):
                s = lines[j]
                if s.startswith("Summary value, 2026 edition:") and not summ:
                    summ = s.split(":", 1)[1].split("|")[0].strip()
                    mv = re.search(r"value type (\w+)", s)
                    vt = mv.group(1) if mv else ""
                mm = re.match(r"^Measurements in the listing: (\d+)", s)
                if mm:
                    nmeas = int(mm.group(1))
                j += 1
            rows.append({
                "id": "PDG-%s" % code, "label": "IMPORT", "class": value_class(vt, quark),
                "use": "comparison" if quark else "census", "series": series,
                "source": "III-pat/%s line %d" % (fname, i + 1), "what": "%s: %s" % (particle, desc),
                "table_or_channel": "listing entry %s" % code,
                "value": summ or "no summary value in the 2026 edition",
                "reduction": ("the listing's value type %s" % vt) if vt else "no summary value",
                "measurements_in_listing": nmeas,
                "eligibility": ("an evaluation in a stated calculation scheme, comparison only (bundle sources.md)"
                                if quark else NOT_SORTED)})
            i = j
            continue
        i += 1


def decay_rows(fname, rows):
    path = os.path.join(BUNDLE, fname)
    particle = ""
    for k, ln in enumerate(open(path, encoding="utf-8").read().split("\n")):
        if ln.startswith("## "):
            particle = ln[3:].strip()
        m = re.match(r"^- (\S+) · (.*)$", ln)
        if not m:
            continue
        code, rest = m.group(1), m.group(2)
        parts = [p.strip() for p in rest.split(" · ")]
        mode = parts[0]
        value = parts[1] if len(parts) > 1 else "no summary value in the 2026 edition"
        mv = re.search(r"value type (\w+)", rest)
        vt = mv.group(1) if mv else ""
        rows.append({
            "id": "PDG-%s" % code, "label": "IMPORT", "class": value_class(vt),
            "use": "census", "series": "PDG2026-decays", "source": "III-pat/%s line %d" % (fname, k + 1),
            "what": "%s: channel %s" % (particle, mode), "table_or_channel": "decay mode %s" % code,
            "value": value, "reduction": ("the listing's value type %s" % vt) if vt else "no summary value",
            "eligibility": NOT_SORTED})


def table_rows(fname, rows, series, rowlabel):
    """Every particle row of a summary table (the frozen list or the wider list)."""
    path = os.path.join(BUNDLE, fname)
    head = None
    for k, ln in enumerate(open(path, encoding="utf-8").read().split("\n")):
        if not ln.startswith("|"):
            continue
        cells = [c.strip() for c in ln.strip().strip("|").split("|")]
        if head is None:
            head = cells
            continue
        if set("".join(cells)) <= set("-: "):
            continue
        rec = dict(zip(head, cells))
        name = rec.get("Listing name") or rec.get(head[1], "") or cells[0]
        rows.append({
            "id": "%s-%d" % (rowlabel, len([r for r in rows if r["id"].startswith(rowlabel + "-")]) + 1),
            "label": "IMPORT", "class": "assignment", "use": "census", "series": series,
            "source": "III-pat/%s line %d" % (fname, k + 1), "what": "particle row %s" % name,
            "value": "; ".join("%s=%s" % (h, rec.get(h, "")) for h in head if rec.get(h, "")),
            "eligibility": ("the listing's quantum numbers are the classification's where the listing does not give "
                            "them as measured; its rest energy and width carry their own value types (bundle "
                            "sources.md); " + NOT_SORTED)})


def calibration_rows(rows):
    fname = "primary_calibrations.md"
    path = os.path.join(BUNDLE, fname)
    sec, sub, head = "", "", None
    for k, ln in enumerate(open(path, encoding="utf-8").read().split("\n")):
        if ln.startswith("## "):
            sec = ln[3:].strip()
            head = None
            continue
        if ln.startswith("### "):
            sub = ln[4:].strip()
            head = None
            continue
        if ln.startswith("**Table"):
            head = None
        if not ln.startswith("|"):
            continue
        cells = [c.strip() for c in ln.strip().strip("|").split("|")]
        if head is None:
            head = cells
            continue
        if set("".join(cells)) <= set("-: "):
            continue
        use, series = "census", "HIST-" + sec.split(":")[0].replace(" ", "")
        note = "raw or printed reading of the publication, transcribed from its page images"
        if sub.startswith("1.2"):
            use = "held-out" if cells[0] == "58" else "anchor"
            note = ("Table XX summary row of drop %s; drops 1 to 57 enter the reduced step, drop 58 is the reserved "
                    "forward test (manuscript section 3.5)" % cells[0])
        elif sub.startswith("2.2"):
            use = "anchor"
            note = "sodium stopping-potential reading (Table I); the sodium slope is the anchor"
        elif sub.startswith("2.3"):
            use = "test"
            note = "lithium reading (Table III), the forward test of the sodium slope"
        elif sub.startswith("3.2"):
            use = "test" if cells[0] == "17" else "anchor"
            note = ("torsion-arm result of experiment %s; experiments 1 to 16 predict experiment 17's motions "
                    "(manuscript section 3.5)" % cells[0])
        rows.append({
            "id": "HIST-%s-%d" % (series.split("-")[1], len([r for r in rows if r.get("series") == series]) + 1),
            "label": "OBSERVED", "class": "primary", "use": use, "series": series,
            "source": "III-pat/%s line %d (%s)" % (fname, k + 1, sub),
            "what": note, "value": "; ".join("%s=%s" % (h, c) for h, c in zip(head, cells)),
            "eligibility": "primary instrument reading; its reduction carries the HIST atoms (Stokes drag, the "
                           "stopping-potential work relation, the inverse-square torsion reduction: IMPORT; the "
                           "primitive-step identification: UNTRACED)"})


def gravity_rows(rows):
    fname = "gravity_tests.md"
    lines = open(os.path.join(BUNDLE, fname), encoding="utf-8").read().split("\n")
    for k, ln in enumerate(lines):
        if not ln.startswith("### "):
            continue
        block = []
        for s in lines[k + 1:]:
            if s.startswith("### ") or s.startswith("## "):
                break
            block.append(s)
        text = "\n".join(block)
        unverified = "UNVERIFIED" in text
        theory = ""
        mt = re.search(r"\*\*What theory enters[^*]*\*\*:?\s*(.*)", text)
        if mt:
            theory = mt.group(1).strip()[:400]
        rows.append({
            "id": "GRAV-%d" % (len([r for r in rows if r["id"].startswith("GRAV-")]) + 1),
            "label": "IMPORT" if not unverified else "UNTRACED", "class": "reduction", "use": "census",
            "series": "GRAVITY-TESTS", "source": "III-pat/%s line %d" % (fname, k + 1), "what": ln[4:].strip(),
            "value": "the result as published, in the block" if not unverified else "UNVERIFIED in the bundle; no number",
            "eligibility": ("the publication's reduction; theory entering it as the block states (comparison): "
                            + (theory or "see the block")),
            "bears_on": "no constant of the 27: every fall comparison has zero derivative in them (manuscript "
                        "section 2.6); the composition-dependent channel constrains lambda_G Delta s_G (III-up III-10)"})


def rratio_rows(rows):
    fname = "R_ratio_compilation.dat"
    n = 0
    for k, ln in enumerate(open(os.path.join(BUNDLE, fname), encoding="utf-8", errors="replace").read().split("\n")):
        s = ln.strip()
        if not s or not re.match(r"^[0-9]", s):
            continue
        n += 1
        rows.append({"id": "RRATIO-%d" % n, "label": "IMPORT", "class": "comparison", "use": "comparison",
                     "series": "RRATIO", "source": "III-pat/%s line %d" % (fname, k + 1),
                     "what": "electron-positron hadron-production ratio point", "value": s,
                     "eligibility": "quantum electrodynamics and quantum chromodynamics enter its inference; "
                                    "comparison only (III-up.md section III-21)"})


def lean_rows():
    """The roster table and the edition-1 values, read from Evidence.lean."""
    src = open(os.path.join(Q, "Quarks", "Core", "Evidence.lean"), encoding="utf-8").read()

    def table(name):
        body = re.search(r"def %s : Whole → ℤ\n(.*?)\n\n" % name, src, re.S).group(1)
        vals = dict(re.findall(r"\.(H\d+[a-d]?) => (-?\d+)", body))
        default = re.search(r"\| _ => (-?\d+)", body)
        return vals, (default.group(1) if default else None)

    keys = ["H01a", "H01b", "H02", "H03a", "H03b", "H03c", "H04a", "H04b", "H05", "H06a", "H06b", "H06c", "H06d",
            "H07", "H08", "H09", "H10", "H11", "H12", "H13", "H14", "H15a", "H15b", "H15c", "H16a", "H16b",
            "H17a", "H17b", "H18", "H19a", "H19b", "H20", "H21a", "H21b", "H22", "H23", "H24a", "H24b", "H25",
            "H26", "H27"]
    cols = {c: table(c) for c in ("rosterQ", "roster2I3", "rosterB", "rosterS", "rosterC", "rosterBp")}

    def val(c, k):
        v, d = cols[c]
        return int(v.get(k, d))

    rows = []
    for k in keys:
        rows.append({
            "id": "ROSTER-%s-Q" % k, "label": "OBSERVED", "class": "reduction", "use": "constraint",
            "series": "ROSTER", "source": "III-hadrons.md Frozen roster (BN section 9, BNC-E01); Evidence.Row.rosterQ",
            "what": "reported whole charge Q = q/e of roster whole %s" % k, "value": str(val("rosterQ", k)),
            "units": "proton charge", "forward_observable": "Evidence.holds (charge w): HasSum (theta.share w) Q, on "
            "electric P5 with e = q_p (UNTRACED)", "domain": "the tagged whole", "eligibility":
            "OBSERVED as reported (BN); the primary deflection and neutrality reductions are traced in QS-10B",
            "bears_on": "the electric modal shares of the whole (their sum); no constant of the 27 (charge ratios "
                        "have zero derivative in them, manuscript section 2.1)"})
        rows.append({
            "id": "ROSTER-%s-CLS" % k, "label": "IMPORT", "class": "assignment", "use": "test", "series": "ROSTER",
            "source": "III-hadrons.md Frozen roster; Evidence.Row.roster2I3, rosterB, rosterS, rosterC, rosterBp",
            "what": "classification (2I3, B, S, C, B') of roster whole %s" % k,
            "value": "(%d, %d, %d, %d, %d)" % tuple(val(c, k) for c in ("roster2I3", "rosterB", "rosterS", "rosterC",
                                                                          "rosterBp")),
            "eligibility": "IMPORT classification with the qualifications printed in III-hadrons.md (H08, H09, H11, "
                           "H12, H13, H21, H22, H23, H25, H26, H27)", "bears_on": "the residual test UP-T01"})
    spins = dict(re.findall(r"\.(H\d+[a-d]?) => some (\d+)", re.search(
        r"def measuredTwiceSpin.*?\n\n", src, re.S).group(0)))
    for k, j in spins.items():
        rows.append({"id": "SPIN-%s" % k, "label": "OBSERVED", "class": "reduction", "use": "constraint",
                     "series": "ROSTER", "source": "III-up.md section III-21, Spin parity (BN-E03); "
                     "Evidence.Row.measuredTwiceSpin", "what": "measured whole spin of %s" % k,
                     "value": "2j = %s" % j, "forward_observable": "Evidence.holds (spin w): 2j = l, l = |k| + 2h",
                     "eligibility": "the measured-spin subset (OPL-0383 to 0387, OBSERVED as reported)",
                     "bears_on": "the spin sector unknowns of the whole"})
    for key, (lo, hi) in {"K": ("5.284", "5.302"), "D": ("8.81", "11.13"), "Bd": ("504.9", "508.7"),
                          "Bs": ("17760", "17772")}.items():
        assert ("%s => some (%s, %s)" % (key, lo, hi)) in src, key
        rows.append({"id": "WINDOW-%s" % key, "label": "IMPORT", "class": "evaluated", "use": "constraint",
                     "series": "WINDOWS", "source": "III-patterns_manuscript.md section 2.3; Evidence.Row.mesonWindow",
                     "what": "neutral-meson rate window, system %s" % key, "value": "[%s, %s]" % (lo, hi),
                     "units": "rad/ns", "forward_observable": "Evidence.holds (window s): l <= d * pi * v_F/L_F <= u, "
                     "on MX-P05 (IMPORT) and MX-P06 (UNTRACED)", "eligibility": "evaluated (IMPORT); read as the "
                     "admitted set on the source's domain; a quoted standard uncertainty is not a hard exclusion "
                     "boundary (QS-01_plan.md section 7, step 2)", "bears_on": "v_F/L_F and the flavour gaps"})
    for key, what, value in (("oil", "the oil-drop step Delta of Millikan 1913", "4.774e-10 statC"),
                             ("voltage", "the sodium stopping slope S_Na of Millikan 1916", "4.128e-15 V s"),
                             ("torsion", "G from the Cavendish 1798 torsion-arm inverse", "6.73858e-11 m^3 kg^-1 s^-2")):
        rows.append({"id": "ANCHOR-%s" % key, "label": "IMPORT", "class": "reduction", "use": "anchor",
                     "series": "HIST", "source": "III-patterns_manuscript.md section 3.5; P_REPORT.md section 1a; "
                     "Evidence.Row.anchorValue", "what": what, "value": value,
                     "forward_observable": "Evidence.Obs.anchor (log-linear row of the pilot)",
                     "eligibility": "the reduction of OBSERVED instrument readings through the HIST atoms "
                                    "(IMPORT apparatus laws; the primitive-step identification UNTRACED)",
                     "bears_on": {"oil": "kappa_Q s_Q", "voltage": "kappa_Q", "torsion": "G"}[key]})
    return rows


def main():
    files = manifest()
    app = json.load(open(os.path.join(Q, "reports", "QS-02B", "census_appendices.json"), encoding="utf-8"))
    rows = []
    for r in app["rows"]:
        r = dict(r)
        r["series"] = "APPENDICES"
        rows.append(r)
    rows += lean_rows()
    for f in ("properties_quarks.md", "properties_baryons.md", "properties_mesons.md", "properties_leptons.md",
              "properties_bosons.md", "properties_exotics.md"):
        listing_rows(f, rows, "PDG2026-properties")
    listing_rows("searches.md", rows, "PDG2026-searches")
    listing_rows("neutrinos.md", rows, "PDG2026-neutrinos")
    for f in ("decays_quarks.md", "decays_baryons.md", "decays_mesons.md", "decays_leptons.md", "decays_bosons.md",
              "decays_exotics.md"):
        decay_rows(f, rows)
    table_rows("particles_summary.md", rows, "PDG2026-frozen-list", "PDG-ROW")
    table_rows("all_particles_2026.md", rows, "PDG2026-wider-list", "PDG-WIDE")
    calibration_rows(rows)
    gravity_rows(rows)
    rratio_rows(rows)
    seen = {}
    for r in rows:
        if r["id"] in seen:
            seen[r["id"]] += 1
            r["id"] = "%s#%d" % (r["id"], seen[r["id"]])
        else:
            seen[r["id"]] = 1
    series = {
        "APPENDICES": {"publication": "the six quark appendices, III-hadrons and III-antimatter (wp47 appendices)",
                       "note": "each row carries its own publication, apparatus and eligibility fields as the "
                               "passage gives them ('not stated in the passage' where it does not)"},
        "ROSTER": {"publication": "BN section 9, BNC-E01, through III-hadrons.md (frozen roster)",
                   "edition": "the agreed OP-R[BN] table"},
        "WINDOWS": {"publication": "the evaluated neutral-meson rates as quoted in manuscript section 2.3",
                    "edition": "PDG as quoted there"},
        "HIST": {"publication": "Millikan 1913 (Phys. Rev. 2, 109), Millikan 1916 (Phys. Rev. 7, 355), Cavendish "
                                "1798 (Phil. Trans. 88, 469)", "reduction": "as each publication gives it"},
        "PDG2026-properties": {"publication": PDG_PUB, "edition": PDG_ED,
                               "apparatus": "the experiments behind each entry are listed in the extract (document "
                                            "code, publication, DOI, technique)"},
        "PDG2026-searches": {"publication": PDG_PUB, "edition": PDG_ED},
        "PDG2026-neutrinos": {"publication": PDG_PUB, "edition": PDG_ED},
        "PDG2026-decays": {"publication": PDG_PUB, "edition": PDG_ED,
                           "note": "summary values only; the measurements behind each mode are in the database"},
        "PDG2026-frozen-list": {"publication": PDG_PUB, "edition": PDG_ED},
        "PDG2026-wider-list": {"publication": PDG_PUB, "edition": PDG_ED},
        "GRAVITY-TESTS": {"publication": "the primary publications named in each block of gravity_tests.md",
                          "note": "compiled 29 November 2026 by a Claude agent from each publication or preprint"},
        "RRATIO": {"publication": "the Particle Data Group's compilation file of R (its header gives its sources; "
                                  "1400 points dated 12.08.2019)"},
    }
    for s in ("HIST-1.Millikan1913", "HIST-2.Millikan1916", "HIST-3.Cavendish1798"):
        series[s] = series["HIST"]
    counts = {}
    for r in rows:
        counts[r.get("series", "?")] = counts.get(r.get("series", "?"), 0) + 1
    out = {
        "edition": 1,
        "date": "2026-11-30",
        "writer": "QS-02B, a Claude agent (make_observations.py)",
        "note": ("Evidence edition 1: the census of every observation on file, before the common predicate is "
                 "frozen (QS-01_plan.md section 7, step 1). One row per appendix evidence item, roster whole, "
                 "measured spin, meson window, historical anchor and reading, Particle Data Group listing entry, "
                 "decay mode, search entry, particle row, gravity-test block and R-ratio point. Shared fields are "
                 "given once per series and inherited by its rows. A row enters Quarks.Core.Evidence.Agrees only "
                 "where a forward map from the unknowns is derived (predicate_rows); every other row is census, "
                 "with its missing map named in missing_maps. A value not on file is absent, never zero. A later "
                 "prompt that adds a forward map issues edition 2 with its own hash (section 7, step 8)."),
        "bundle": {"path": BUNDLE, "files": files},
        "predicate_rows": {
            "anchor": ["ANCHOR-oil", "ANCHOR-voltage", "ANCHOR-torsion"],
            "window": ["WINDOW-K", "WINDOW-D", "WINDOW-Bd", "WINDOW-Bs"],
            "charge": "ROSTER-<key>-Q for all 41 roster wholes",
            "spin": "SPIN-<key> for H01a, H01b, H15a, H15b, H15c",
            "restEnergy": "none in edition 1: the rest-energy rows are evaluations (PDG2026-properties, value types "
                          "V, AC, FC, E) whose eligibility is traced entry by entry in QS-10B; the predicate's "
                          "rest-energy component holds for every theta until a value is supplied, and constrains "
                          "only the ownership, store-energy and binding unknowns when it is"},
        "missing_maps": [
            {"rows": "PDG listing entries other than the above (properties, decays, searches, neutrinos)",
             "missing": "a derived forward map from the seven waves of a tagged whole to the listed quantity (a rest "
                        "energy through the ownership map; a branching fraction through the event maps; a lifetime "
                        "through the opportunity distribution)", "consequence": "census only in edition 1"},
            {"rows": "free fractional-charge searches and other finite null searches",
             "missing": "exposure, acceptance, efficiency, background and confidence procedure for the expected "
                        "detectable yield (III-up.md section III-14)",
             "consequence": "the yield on CU-P11's domain is zero at every exposure; a named search's number is not "
                            "evaluated"},
            {"rows": "gravity tests", "missing": "none needed for the 27 constants: every fall comparison has zero "
                                                 "derivative in them", "consequence": "census; lambda_G needs the "
                                                 "differential release in a measured varying tide"},
            {"rows": "R-ratio points, deep-inelastic and structure-function data",
             "missing": "a production and detection equation from the colour Form",
             "consequence": "comparison only"},
            {"rows": "the 205 electric components, colour, flavour indices, spin actions of tagged wholes",
             "missing": "the laboratory-to-mode registration of the modal probe (III-up D2)",
             "consequence": "no row on file reads them; they stay free unknowns of Theta"}],
        "series": series,
        "counts": counts,
        "rows": rows,
    }
    data = json.dumps(out, ensure_ascii=False, indent=0)
    open(OUT, "w", encoding="utf-8", newline="\n").write(data)
    print("%d rows written to %s" % (len(rows), OUT))
    print(json.dumps(counts, indent=0))


if __name__ == "__main__":
    main()
