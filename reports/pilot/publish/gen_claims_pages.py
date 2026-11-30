# -*- coding: utf-8 -*-
"""Write the claims page of each internal space (and of the closing manuscript) for the repository
particle-reconstruction-lean-proofs, from the independent audit's index and the pilot's machine readings. A program,
not an agent (the author, msg_810). Statuses are never raised by guesswork:
  * VERIFIED / NON-FORMAL / BLOCKED / FORMALIZATION MISMATCH are the audit's (reports/LEAN-3_claims.json);
  * a MISMATCH claim whose faithful statement was proved in the repair round (Pilot.Closed.<claim> concluding
    Pilot.Faithful.<claim>, no hypothesis) is shown as VERIFIED (faithful statement, repair round), not yet re-audited;
  * a BLOCKED claim whose listed goals were all closed by the pilot is shown as BLOCKED, with "goal closed" and the
    closure's name: whether the closed goal closes the claim is a claim-level check not yet made.
Usage: python -I -B -X utf8 gen_claims_pages.py <out_dir>"""
import io
import json
import os
import re
import sys

ROOT = r"~/lean\patterns"
OUT = sys.argv[1]
SPACES = {"Q": ("Electric-Charge", "Electric charge", "III-pat-q.md"), "C": ("Color", "Colour", "III-pat-col.md"),
          "F": ("Flavor", "Flavour", "III-pat-fl.md"), "S": ("Spin-from-Internal-Geometry", "Spin", "III-pat-sp.md"),
          "I": ("Inertia", "Inertia", "III-pat-in.md"), "G": ("Gravitational-Coupling", "Gravitational coupling", "III-pat-gc.md"),
          "E": ("Charge-Coupling", "Charge coupling", "III-pat-ec.md"), "T": ("Seven-Spaces", "The seven spaces together (the closing manuscript)", "III-patterns.md")}
SITE = "https://chrisbergstrombeamish.github.io/general-relativity/Internal-Spaces/%s/Patterns.html"
REPO = "https://github.com/ChrisBergstromBeamish/particle-reconstruction-lean-proofs"

claims = json.load(io.open(os.path.join(ROOT, "reports", "LEAN-3_claims.json"), encoding="utf-8"))["claims"]
deps = []
for t in ("MF", "MA", "R"):
    p = os.path.join(ROOT, "reports", "pilot", t, "deps.json")
    if os.path.isfile(p):
        deps += json.load(io.open(p, encoding="utf-8"))
closed = {d["name"]: d for d in deps if d["name"].startswith("Pilot.Closed.") and d["kind"] == "theorem" and not d["propHyps"]}
faithful = {d["name"][len("Pilot.Closed."):]: d["name"] for d in closed.values() if d["conclHead"].startswith("Pilot.Faithful.")}
goal_closed = {}
for d in closed.values():
    h = d["conclHead"]
    if h.endswith("_goal"):
        goal_closed[h] = d["name"]


def us(cid):
    return re.sub(r"[.\-]", "_", cid)


def esc(s):
    return str(s).replace("|", "\\|").replace("\n", " ")


summary = {}
for code, (folder, title, src) in SPACES.items():
    rows = [c for c in claims if c["document"] == code]
    counts = {}
    lines = []
    for c in rows:
        st = c["status"]
        names = list(c.get("lean") or [])
        now = st
        note = ""
        if st == "FORMALIZATION MISMATCH" and us(c["id"]) in faithful:
            now = "VERIFIED (faithful statement, repair round; not yet re-audited)"
            names = [faithful[us(c["id"])]] + names
        elif st == "BLOCKED":
            goals = [n for n in names if n.endswith("_goal")]
            done = [goal_closed[g] for g in goals if g in goal_closed]
            if goals and len(done) == len(goals):
                note = "goal closed by the pilot (%s); whether it closes the claim is not yet checked" % ", ".join("`%s`" % x for x in done)
            elif done:
                note = "part of its goals closed by the pilot (%s)" % ", ".join("`%s`" % x for x in done)
        counts[now] = counts.get(now, 0) + 1
        lines.append("| %s | %s | %s | %s | %s |" % (esc(c["id"]), esc(c["location"]), esc(now), esc(", ".join("`%s`" % n for n in names[:6]) + (" …" if len(names) > 6 else "")),
                                                   esc((c.get("reason") or "")[:300] + ((" — " + note) if note else ""))))
    summary[folder] = counts
    head = ["# %s: the claims and their Lean status" % title, "",
            "The document: %s. The Lean library of this repository builds with `lake build`; GitHub rebuilds it on every change." % (
                ("[its publication page](%s)" % (SITE % folder)) if code != "T" else "the manuscript that ties the seven spaces together, on the site"),
            "",
            "**How to read the status.** VERIFIED UNDER STATED PREMISES: a faithful formal statement with a checked proof, conditional on the premises it names at their labels. "
            "BLOCKED: the document derives it; the exact missing Lean definition, bridge or computation is named in the independent audit. "
            "NON-FORMAL CLAIM: empirical, historical or interpretive, outside this mathematical verification. "
            "FORMALIZATION MISMATCH: the audit found that the Lean theorem offered proved a different statement; where the repair round proved the faithful statement, the row says so. "
            "Lean checks the mathematics; it does not by itself establish empirical truth, and it does not check the translation of prose into mathematics: that is what the independent audit (`reports/LEAN-3_audit.md`) did, claim by claim.",
            "",
            "**Check it yourself.** You can ask an AI agent to check these Lean derivations: point it to this repository, to this page and to the audit. The full mathematics and physics are in the Lean files; the full appendices will be written once our AI usage resets.",
            "",
            "**Counts:** " + "; ".join("%s %d" % (k, v) for k, v in sorted(counts.items())) + " (of %d claims)." % len(rows), "",
            "| Claim | Where in the document | Status | Lean names | Reason (from the audit) |", "|---|---|---|---|---|"]
    d = os.path.join(OUT, "internal-spaces", folder) if code != "T" else os.path.join(OUT, "manuscript")
    os.makedirs(d, exist_ok=True)
    io.open(os.path.join(d, "README.md"), "w", encoding="utf-8", newline="\n").write("\n".join(head + lines) + "\n")
json.dump(summary, io.open(os.path.join(OUT, "claims_summary.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
for k, v in summary.items():
    print(k, v)
