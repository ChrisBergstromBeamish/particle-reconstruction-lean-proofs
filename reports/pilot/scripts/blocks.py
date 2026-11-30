# -*- coding: utf-8 -*-
"""Step 1 of the pilot, decouple: the independent blocks of a declaration of unknowns and relations.

The method is the design engine's parameter collapse (engine branch sprint2-machinery, commit 4e2b4261,
core/agent_control_plane/parameter_collapse.py, _blocks at lines 1039-1094, file sha256 e0c1545882981127...):
blocks are the connected components of the parameters joined by `couples` relations over their closed read
sets (a derived parameter is replaced by the parameters behind it, through its writing relations; closure
stops at settable and set-up parameters); a relation is a hub when removing it would split its block.

This file re-implements that method in a few lines, so that no physics file is read by an engine process.
`--engine-parity` then runs the engine's own `blocks()` on an OPAQUE copy of the declaration (every id
replaced by P001.., R001..; no text of the documents), in a separate process, from the scratchpad, with
`python -I -B` (nothing written into the engine's worktree), and compares the two partitions.

Usage: python -I -B blocks.py <declaration.json> <out_blocks.json> [--engine-parity <scratch_dir>]
"""
import hashlib
import json
import os
import subprocess
import sys

ENGINE = r"~/wt\s2-int"


class UF:
    def __init__(self, items):
        self.p = {x: x for x in items}

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def join(self, xs):
        xs = list(xs)
        for y in xs[1:]:
            a, b = self.find(xs[0]), self.find(y)
            if a != b:
                self.p[max(a, b)] = min(a, b)

    def groups(self):
        g = {}
        for x in self.p:
            g.setdefault(self.find(x), []).append(x)
        return sorted((sorted(v) for v in g.values()), key=lambda v: (-len(v), v[0]))


def closed_reads(decl):
    params = {p["id"]: p for p in decl["parameters"]}
    writers = {}
    for r in decl["relations"]:
        for w in r.get("writes", []):
            writers.setdefault(w, []).append(r)
    memo = {}

    def close(pid, seen=()):
        if params[pid]["kind"] != "derived":
            return {pid}
        if pid in memo:
            return memo[pid]
        if pid in seen:
            raise ValueError("derived cycle at " + pid)
        out = set()
        for w in writers.get(pid, []):
            for q in w["reads"]:
                if q in params:
                    out |= close(q, seen + (pid,))
        memo[pid] = out
        return out

    return {r["id"]: set().union(*[close(q) for q in r["reads"] if q in params] or [set()]) for r in decl["relations"]}


def blocks(decl):
    params = [p["id"] for p in decl["parameters"] if p["kind"] != "derived"]
    rel = {r["id"]: r for r in decl["relations"]}
    closed = closed_reads(decl)
    joining = [rid for rid in sorted(rel) if rel[rid].get("role", "couples") == "couples"]
    uf = UF(params)
    for rid in joining:
        if len(closed[rid]) >= 2:
            uf.join(sorted(closed[rid]))
    out = []
    for comp in uf.groups():
        cset = set(comp)
        joined_by = [rid for rid in joining if len(closed[rid]) >= 2 and closed[rid] <= cset]
        hubs = []
        for rid in joined_by:
            uf2 = UF(comp)
            for other in joined_by:
                if other != rid:
                    uf2.join(sorted(closed[other]))
            parts = uf2.groups()
            if len(parts) > 1:
                hubs.append({"relation_id": rid, "reads": len(closed[rid]), "would_split_into": sorted((len(p) for p in parts), reverse=True)})
        hubs.sort(key=lambda h: (-h["reads"], h["relation_id"]))
        touching = [rid for rid in sorted(rel) if closed[rid] & cset]
        out.append({"members": comp, "size": len(comp), "joined_by": joined_by, "touching": touching, "hubs": hubs})
    return out


def opaque_copy(decl):
    """The declaration with every id replaced and every text field emptied: structure only."""
    pmap = {p["id"]: "P%03d" % i for i, p in enumerate(decl["parameters"], 1)}
    rmap = {r["id"]: "R%03d" % i for i, r in enumerate(decl["relations"], 1)}
    ev = [{"record": "pilot-opaque", "detail": "structure only"}]
    o = {"schema_version": "pcts-declaration/1", "space_id": "pilot-opaque",
         "parameters": [{"id": pmap[p["id"]], "kind": p["kind"], "domain": None, "source": "pilot-opaque", "status": "OPEN"} for p in decl["parameters"]],
         "relations": []}
    for r in decl["relations"]:
        q = {"id": rmap[r["id"]], "reads": [pmap[x] for x in r["reads"]], "kind": "relation", "evidence": ev, "source": "pilot-opaque"}
        if r.get("writes"):
            q["writes"] = [pmap[x] for x in r["writes"]]
            q["action"] = "pilot"
        if any(decl_kind(decl, x) == "derived" for x in r["reads"]):
            q["action"] = "pilot"
        role = r.get("role", "couples")
        q["role"] = role
        if role == "non-coupling":
            q["reason"] = "pilot-opaque"
        o["relations"].append(q)
    return o, {v: k for k, v in pmap.items()}


def decl_kind(decl, pid):
    for p in decl["parameters"]:
        if p["id"] == pid:
            return p["kind"]
    return None


ENGINE_CHILD = r'''
import json, sys
sys.path.insert(0, %r)
import core.agent_control_plane.parameter_collapse as pc
d = json.load(open(sys.argv[1], encoding="utf-8"))
errs = pc.structural_errors(d)
out = {"structural_errors": errs}
if not errs:
    out["blocks"] = [b["members"] for b in pc.blocks(d)]
    out["hubs"] = [[h["relation_id"] for h in b["hubs"]] for b in pc.blocks(d)]
json.dump(out, open(sys.argv[2], "w", encoding="utf-8"), indent=1)
''' % ENGINE


def engine_parity(decl, mine, scratch):
    os.makedirs(scratch, exist_ok=True)
    o, back = opaque_copy(decl)
    src = os.path.join(scratch, "opaque_declaration.json")
    res = os.path.join(scratch, "engine_blocks.json")
    child = os.path.join(scratch, "engine_child.py")
    json.dump(o, open(src, "w", encoding="utf-8"), indent=1)
    open(child, "w", encoding="utf-8").write(ENGINE_CHILD)
    subprocess.run([sys.executable, "-I", "-B", child, src, res], cwd=scratch, check=True)
    eng = json.load(open(res, encoding="utf-8"))
    if eng["structural_errors"]:
        return {"agree": False, "engine_structural_errors": eng["structural_errors"]}
    eng_part = sorted(sorted(back[x] for x in b) for b in eng["blocks"])
    my_part = sorted(b["members"] for b in mine)
    return {"agree": eng_part == my_part, "engine_blocks": len(eng_part), "pilot_blocks": len(my_part),
            "engine_commit": "4e2b4261", "engine_file_sha256": hashlib.sha256(open(os.path.join(ENGINE, "core", "agent_control_plane", "parameter_collapse.py"), "rb").read()).hexdigest()}


def main():
    a = sys.argv[1:]
    decl = json.load(open(a[0], encoding="utf-8"))
    bl = blocks(decl)
    out = {"declaration": os.path.basename(a[0]),
           "declaration_sha256": hashlib.sha256(open(a[0], "rb").read()).hexdigest(),
           "parameters": len(decl["parameters"]), "relations": len(decl["relations"]),
           "blocks": bl}
    untouched = sorted(set(p["id"] for p in decl["parameters"]) - set().union(*[set(r["reads"]) for r in decl["relations"]] or [set()]))
    out["untouched_parameters"] = untouched
    if "--engine-parity" in a:
        out["engine_parity"] = engine_parity(decl, bl, a[a.index("--engine-parity") + 1])
    json.dump(out, open(a[1], "w", encoding="utf-8", newline="\n"), indent=1, ensure_ascii=False)
    print("parameters %d | relations %d | blocks %d (sizes %s) | untouched %d%s" % (
        len(decl["parameters"]), len(decl["relations"]), len(bl), [b["size"] for b in bl], len(untouched),
        (" | engine parity: %s" % out["engine_parity"].get("agree")) if "engine_parity" in out else ""))


if __name__ == "__main__":
    main()
