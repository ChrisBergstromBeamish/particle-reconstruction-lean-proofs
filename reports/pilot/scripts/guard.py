# -*- coding: utf-8 -*-
"""The pilot's guard: nothing frozen changes, and no premise is added (29 November 2026).

  python -I -B guard.py freeze <manifest.json> <file> [<file> ...]
      Write the sha256 of every file (paths relative to the Lean project root) to the manifest.
  python -I -B guard.py check <manifest.json> [<manifest.json> ...]
      Fail if any frozen file changed or is missing.
  python -I -B guard.py audit <deps.json> <register.json>
      Read the machine records written by Pilot/Meta.lean and the pilot's register, and fail on:
      G2  a forbidden token in a Pilot/*.lean file (sorry, admit, an axiom declaration, native_decide,
          implemented_by, extern, unsafe, a kernel-skipping option);
      G2  a theorem of a Pilot module resting on an axiom outside propext, Classical.choice, Quot.sound;
      G4  a theorem in Pilot.Split, Pilot.Closed, Pilot.Proof, Pilot.Unfixed or Pilot.Fixes with a
          propositional hypothesis whose head constant is not allowed for that namespace (the lists are
          fixed in audit(), not chosen by a track: a split may assume only registered leaves; a premise is
          a leaf of kind H with its label);
      G5  a leaf whose kind is not M, H, R or O; an H leaf without a premise and its label; an M leaf
          marked proved without a theorem whose conclusion is the leaf and that has no hypothesis.
Exit status 0 only when every check passes. Nothing is written except the manifest (freeze).
"""
import hashlib
import json
import os
import re
import sys

ROOT = r"~/lean\patterns"
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}
LABELS = {"DERIVED", "OBSERVED", "EXPLANATION", "HINT", "IMPORT", "UNTRACED"}
KINDS = {"M", "H", "R", "O"}
FORBIDDEN = [r"\bsorry\b", r"\badmit\b", r"^\s*axiom\s", r"\bnative_decide\b", r"\bimplemented_by\b",
             r"@\[\s*extern", r"\bunsafe\b", r"debug\.skipKernelTC", r"\bdecide\s*\+native\b"]


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def freeze(manifest, files):
    rec = {}
    for f in files:
        p = f if os.path.isabs(f) else os.path.join(ROOT, f)
        rel = os.path.relpath(p, ROOT).replace("\\", "/") if p.lower().startswith(ROOT.lower()) else p.replace("\\", "/")
        rec[rel] = sha(p)
    json.dump({"files": rec}, open(manifest, "w", encoding="utf-8", newline="\n"), indent=1, ensure_ascii=False)
    print("frozen %d files in %s" % (len(rec), manifest))


def check(manifests):
    bad = []
    n = 0
    for m in manifests:
        for rel, h in json.load(open(m, encoding="utf-8"))["files"].items():
            n += 1
            p = rel if os.path.isabs(rel) else os.path.join(ROOT, rel)
            if not os.path.isfile(p):
                bad.append("MISSING " + rel)
            elif sha(p) != h:
                bad.append("CHANGED " + rel)
    for b in bad:
        print("G1 " + b)
    print("G1 frozen files: %d checked, %d changed or missing" % (n, len(bad)))
    return not bad


def audit(deps_path, reg_path):
    deps = json.load(open(deps_path, encoding="utf-8"))
    reg = json.load(open(reg_path, encoding="utf-8"))
    problems = []
    pilot_dir = os.path.join(ROOT, "Pilot")
    for dp, _, fs in os.walk(pilot_dir):
        for f in fs:
            if f.endswith(".lean") and f != "Meta.lean":
                text = open(os.path.join(dp, f), encoding="utf-8").read()
                text_nc = re.sub(r"/-.*?-/", "", text, flags=re.S)
                text_nc = re.sub(r"--[^\n]*", "", text_nc)
                for pat in FORBIDDEN:
                    if re.search(pat, text_nc, flags=re.M):
                        problems.append("G2 forbidden %s in %s" % (pat, os.path.relpath(os.path.join(dp, f), ROOT)))
    by_name = {d["name"]: d for d in deps}
    for d in deps:
        if d["module"].startswith("Pilot") and d["kind"] == "theorem":
            extra = set(d["axioms"]) - FOUNDATIONS
            if extra:
                problems.append("G2 %s rests on %s" % (d["name"], sorted(extra)))
    # The allowed hypothesis heads are fixed here, not chosen by a track: a split assumes leaves only; a
    # closure of a frozen goal assumes H leaves (premises at their labels) only; a proof of an M leaf
    # assumes nothing; U1 assumes FitsAll only; U2 assumes FitsAll and equalities of observables only.
    leaf_names = [lf.get("name") for lf in reg.get("leaves", [])]
    h_leaves = [lf.get("name") for lf in reg.get("leaves", []) if lf.get("kind") == "H"]
    # Pilot.ForAll (msg_811, "the math holds with any value of k or f(k)"): a theorem for every value of a free
    # scalar or function may assume, about it, only registered leaves (the conditions the documents derive, as H
    # leaves at their labels), never an unregistered condition.
    heads = {"Pilot.Split": leaf_names, "Pilot.ForAll": leaf_names, "Pilot.Closed": h_leaves, "Pilot.Proof": [],
             "Pilot.Unfixed": ["Pilot.Fits.FitsAll"], "Pilot.Fixes": ["Pilot.Fits.FitsAll", "Eq"]}
    for d in deps:
        if d["kind"] != "theorem":
            continue
        for ns, allowed in heads.items():
            if d["name"].startswith(ns + "."):
                if ns in ("Pilot.Unfixed", "Pilot.Fixes"):
                    # one fits predicate per system: Pilot.Unfixed.<S>.x may assume Pilot.Fits.<S> only
                    system = d["name"][len(ns) + 1:].split(".")[0]
                    allowed = ["Pilot.Fits." + system] + (["Eq"] if ns == "Pilot.Fixes" else [])
                for h in d["propHyps"]:
                    if h["head"] not in allowed:
                        problems.append("G4 %s assumes %s (binder %s), not a registered leaf for %s" % (d["name"], h["head"], h["binder"], ns))
    for leaf in reg.get("leaves", []):
        k = leaf.get("kind")
        if k not in KINDS:
            problems.append("G5 leaf %s has kind %r" % (leaf.get("name"), k))
        if k == "H" and (not leaf.get("premise") or leaf.get("label") not in LABELS):
            problems.append("G5 H leaf %s needs its premise and one rule-7 label" % leaf.get("name"))
        if leaf.get("name") not in by_name:
            problems.append("G5 leaf %s is not a declaration of the code" % leaf.get("name"))
        if k == "M" and leaf.get("status") == "proved":
            proofs = [d for d in deps if d["kind"] == "theorem" and d["conclHead"] == leaf["name"] and not d["propHyps"]]
            if not proofs:
                problems.append("G5 M leaf %s marked proved but no theorem without hypotheses concludes it" % leaf["name"])
    for p in problems:
        print(p)
    print("G2/G4/G5: %d declarations read, %d leaves, %d problems" % (len(deps), len(reg.get("leaves", [])), len(problems)))
    return not problems


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    a = sys.argv[1:]
    if a[0] == "freeze":
        freeze(a[1], a[2:])
        return 0
    if a[0] == "check":
        return 0 if check(a[1:]) else 1
    if a[0] == "audit":
        return 0 if audit(a[1], a[2]) else 1
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
