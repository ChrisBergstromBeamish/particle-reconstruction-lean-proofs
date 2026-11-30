# -*- coding: utf-8 -*-
"""Generate, check and summarize the Lean theorems of one system of unknowns (the pilot, 29 November 2026).

The author (msg_809): "I am happy to prove a list of these constants and not yet fixed (if we're not able to fix
them). ... It's entirely possible that there are multiple possible values for these which fit all observed data.
We should just specify an observation that would be used to fix them." And (msg_810): "let's write in in php as
much as possible so we can save tokens when we run it" (programs, not agents, do the uniform work; Python, as he
settled on 22 November, msg_449).

Input: one table (JSON) filled from the documents:
  {"system": "Constants",                       # Lean names: Pilot.P.Constants, Pilot.Fits.Constants, ...
   "index": "PhysicalScale" | ["u1", "u2", ...], # the certified 27 constants, or the names of other unknowns
   "anchors":     [{"id", "row": {"κQ": 1, "sQ": 1}, "source", "label", "what"}],   # observations on file that fix
   "constraints": [{"id", "row": {...}, "sense": "le" | "ge", "source", "label", "what"}],  # on file, bound only
   "candidates":  [{"id", "row": {...}, "source", "what"}]}   # observations NOT on file that would fix
A row gives the exponents of the unknowns in the observable (its logarithmic derivative); entries are integers or
"p/q" strings. Every observable on file must be listed (the predicate "fits all observed data" is built from them).

What the program computes (exact rational arithmetic) and writes as Lean (Pilot/P/<System>.lean), all from the
three lemmas of Pilot/P/Lemmas.lean:
  * Pilot.Fits.<System> v b θ : every anchor equals its value v, every constraint is within its bound b;
    nonempty_<System>: for EVERY v and b there is a point that fits (when anchors and constraints are independent);
  * for each unknown fixed by the anchors: Pilot.Fixes.<System>.<x>, two points that agree on the anchors used agree on x;
  * for each unknown not fixed: Pilot.Unfixed.<System>.<x>, every point that fits all observed data has a partner that
    fits them too and differs in x (for every v and b);
  * for each unknown fixed once the candidate observations are made: Pilot.Fixes.<System>.<x>_by_candidates;
  * for each candidate: Pilot.Needed.<System>.<c>, it cannot be dropped (points agreeing on all the others differ on it);
  * for each direction no listed observation fixes: Pilot.Unfixed.<System>.dir<i>_after_candidates.
Then it builds the module, runs the machine reading and the guard, and writes <out>/summary.json and <out>/TABLE.md.

Usage: python -I -B gen_system.py <table.json> <out_dir>      (from anywhere; paths absolute or relative to cwd)
"""
import hashlib
import json
import os
import subprocess
import sys
from fractions import Fraction as F

ROOT = r"~/lean\patterns"
RANKS_ORDER = ("LQ vQ αQ κQ sQ aC νC MC LF vF IF ΩS sS aI vI κI C aG vG κG lamG G RE cE κE g η").split()
ELAN = os.path.join(os.path.expanduser("~"), ".elan", "bin")


def frac(v):
    return F(v) if not isinstance(v, str) else F(v)


# ---------------- exact linear algebra ----------------

def rref(rows, ncols):
    m = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        piv.append(c)
        r += 1
        if r == len(m):
            break
    return m[:r], piv


def rank(rows, n):
    return len(rref(rows, n)[0]) if rows else 0


def kernel(rows, n):
    """A basis of {k : r.k = 0 for every row r}."""
    if not rows:
        return [[F(int(i == j)) for i in range(n)] for j in range(n)]
    red, piv = rref(rows, n)
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        k = [F(0)] * n
        k[f] = F(1)
        for i, pc in enumerate(piv):
            k[pc] = -red[i][f]
        basis.append(k)
    return basis


def combination(rows, target, n):
    """Weights w with sum_i w_i rows_i = target, or None."""
    m = len(rows)
    if m == 0:
        return None
    # solve rows^T w = target: n equations in m unknowns
    aug = [[rows[i][c] for i in range(m)] + [target[c]] for c in range(n)]
    red, piv = rref(aug, m + 1)
    if m in piv:
        return None
    w = [F(0)] * m
    for i, pc in enumerate(piv):
        w[pc] = red[i][m]
    return w


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


# ---------------- Lean text ----------------

def q(x):
    x = F(x)
    return "(%d : ℚ)" % x.numerator if x.denominator == 1 else "(%d/%d : ℚ)" % (x.numerator, x.denominator)


def vec_def(name, idx_names, vec, doc):
    cases = ["  | .%s => %s" % (idx_names[i], q(v)) for i, v in enumerate(vec) if v != 0]
    zero = "  | _ => 0" if len(cases) < len(idx_names) else ""
    return "/-- %s -/\ndef %s : Idx → ℚ\n%s\n%s\n" % (doc, name, "\n".join(cases), zero)


def generate(tab):
    S = tab["system"]
    certified = tab["index"] == "PhysicalScale"
    names = RANKS_ORDER if certified else list(tab["index"])
    n = len(names)
    pos = {x: i for i, x in enumerate(names)}

    def row_of(ent):
        r = [F(0)] * n
        for k, v in ent["row"].items():
            if k not in pos:
                raise SystemExit("unknown %r in row %s" % (k, ent["id"]))
            r[pos[k]] = frac(v)
        if ent.get("sense") == "ge":
            r = [-x for x in r]
        return r

    anchors, cons, cands = tab.get("anchors", []), tab.get("constraints", []), tab.get("candidates", [])
    A = [row_of(a) for a in anchors]
    C = [row_of(c) for c in cons]
    K = [row_of(c) for c in cands]
    obs = anchors + cands
    rows_obs = A + K
    unit = lambda i: [F(int(j == i)) for j in range(n)]  # noqa: E731

    res = {"system": S, "unknowns": n, "anchors": len(A), "constraints": len(C), "candidates": len(K),
           "rank_anchors": rank(A, n), "rank_anchors_constraints": rank(A + C, n), "rank_with_candidates": rank(A + K, n),
           "per_unknown": {}, "needed": {}, "directions_unfixed_after_candidates": []}
    L = []
    L.append("import Pilot.P.Lemmas")
    if certified:
        L.append("import Patterns.Finite.Ranks")
    L.append("")
    L.append("/-!\n# Pilot.P.%s (GENERATED by reports/pilot/scripts/gen_system.py from %s; do not edit)\n\nThe table's sha256: %s.\n"
             "Every theorem is generated from the three lemmas of `Pilot.P.Lemmas` and checked by the kernel.\n-/" % (S, tab["_file"], tab["_sha"]))
    L.append("")
    L.append("open Pilot.Lin")
    L.append("")
    L.append("namespace Pilot.P.%s" % S)
    L.append("")
    if certified:
        L.append("/-- The unknowns: the 27 physical constants of the certified module (their logarithms). -/")
        L.append("abbrev Idx := Patterns.Finite.Ranks.PhysicalScale")
    else:
        L.append("/-- The unknowns of this system. -/")
        L.append("inductive Idx\n" + "\n".join("  | %s" % x for x in names) + "\n  deriving DecidableEq, Fintype, Repr")
    L.append("")
    if obs:
        L.append("/-- The observables: the anchors on file, then the candidate observations that would fix. -/")
        L.append("inductive Obs\n" + "\n".join("  | %s" % o["id"] for o in obs) + "\n  deriving DecidableEq, Fintype, Repr")
    else:
        L.append("abbrev Obs := Empty")
    L.append("")
    if cons:
        L.append("/-- The constraints on file (bounds; they fix nothing). -/")
        L.append("inductive Con\n" + "\n".join("  | %s" % c["id"] for c in cons) + "\n  deriving DecidableEq, Fintype, Repr")
    else:
        L.append("abbrev Con := Empty")
    L.append("")
    # rows
    def row_fun(fname, ents, rows, typ, doc):
        if not ents:
            return "/-- %s -/\ndef %s : %s → Idx → ℚ := fun e => nomatch e\n" % (doc, fname, typ)
        lines = []
        for e, r in zip(ents, rows):
            for i, v in enumerate(r):
                if v != 0:
                    lines.append("  | .%s, .%s => %s" % (e["id"], names[i], q(v)))
        return "/-- %s -/\ndef %s : %s → Idx → ℚ\n%s\n  | _, _ => 0\n" % (doc, fname, typ, "\n".join(lines))
    L.append(row_fun("row", obs, rows_obs, "Obs", "The row (exponents of the unknowns) of each observable, from the table."))
    L.append(row_fun("conRow", cons, C, "Con", "The row of each constraint (written as `row ⬝ θ ≤ bound`)."))
    if obs:
        L.append("/-- Which observables are on file (anchors); the others are candidates. -/")
        L.append("def onFile : Obs → Bool\n" + "\n".join("  | .%s => %s" % (o["id"], "true" if o in anchors else "false") for o in obs))
    else:
        L.append("def onFile : Obs → Bool := fun e => nomatch e")
    L.append("")
    L.append("end Pilot.P.%s" % S)
    L.append("")
    L.append("namespace Pilot.Fits")
    L.append("open Pilot.P.%s in" % S)
    L.append("/-- Fits all observed data: every anchor on file equals its observed value `v`, every constraint on file is\n"
             "within its bound `b`. One definition; every theorem below uses it. -/")
    L.append("def %s (v : Pilot.P.%s.Obs → ℝ) (b : Pilot.P.%s.Con → ℝ) (θ : Pilot.P.%s.Idx → ℝ) : Prop :=\n"
             "  (∀ o, onFile o = true → dot (row o) θ = v o) ∧ (∀ c, dot (conRow c) θ ≤ b c)" % (S, S, S, S))
    L.append("end Pilot.Fits")
    L.append("")
    L.append("namespace Pilot.P.%s" % S)
    L.append("")
    L.append("theorem fits_shift (v : Obs → ℝ) (b : Con → ℝ) (θ : Idx → ℝ) (h : Pilot.Fits.%s v b θ) (k : Idx → ℚ)\n"
             "    (h1 : ∀ o, onFile o = true → qdot (row o) k = 0) (h2 : ∀ c, qdot (conRow c) k = 0) :\n"
             "    Pilot.Fits.%s v b (θ + toReal k) :=\n"
             "  ⟨fun o ho => by rw [dot_add_of_qdot_zero _ _ (h1 o ho)]; exact h.1 o ho,\n"
             "   fun c => by rw [dot_add_of_qdot_zero _ _ (h2 c)]; exact h.2 c⟩" % (S, S))
    L.append("")
    UN = []  # Unfixed theorems (namespace Pilot.Unfixed.S)
    FX = []  # Fixes theorems
    ND = []  # Needed
    AC = A + C
    for i, x in enumerate(names):
        ent = {"unknown": x}
        w = combination(A, unit(i), n) if A else None
        if w is not None:
            ent["status"] = "fixed by observations on file"
            used = [anchors[j]["id"] for j in range(len(A)) if w[j] != 0]
            ent["fixed_by"] = used
            wname = "w_%s" % x
            wv = list(w) + [F(0)] * len(K)
            L.append("/-- Weights giving the unit vector of `%s` from the anchors. -/" % x)
            L.append("def %s : Obs → ℚ\n%s\n  | _ => 0" % (wname, "\n".join("  | .%s => %s" % (obs[j]["id"], q(wv[j])) for j in range(len(obs)) if wv[j] != 0)))
            L.append("theorem %s_ok : ∀ y, ∑ a, %s a * row a y = if y = .%s then 1 else 0 := by decide +kernel" % (wname, wname, x))
            FX.append((x, wname, used))
        else:
            ks = kernel(AC, n)
            k = next((v for v in ks if v[i] != 0), None)
            if k is None:
                # x is in the span of anchors and constraints but not of anchors: bounded, needs a case argument
                ent["status"] = "bounded by a constraint, not fixed by an anchor: needs a written proof (not generated)"
            else:
                ent["status"] = "not yet fixed"
                kname = "k_%s" % x
                L.append(vec_def(kname, names, k, "A shift orthogonal to every anchor and constraint on file, with a nonzero `%s`." % x))
                L.append("theorem %s_orth : (∀ o, onFile o = true → qdot (row o) %s = 0) ∧ (∀ c, qdot (conRow c) %s = 0) := by decide +kernel" % (kname, kname, kname))
                UN.append((x, kname))
            wk = combination(A + K, unit(i), n) if (A + K) else None
            if wk is not None:
                ent["fixed_once_made"] = [obs[j]["id"] for j in range(len(obs)) if wk[j] != 0]
                ent["candidates_needed"] = [obs[j]["id"] for j in range(len(A), len(obs)) if wk[j] != 0]
                wname = "wc_%s" % x
                L.append("/-- Weights giving the unit vector of `%s` from the anchors and the candidate observations. -/" % x)
                L.append("def %s : Obs → ℚ\n%s\n  | _ => 0" % (wname, "\n".join("  | .%s => %s" % (obs[j]["id"], q(wk[j])) for j in range(len(obs)) if wk[j] != 0)))
                L.append("theorem %s_ok : ∀ y, ∑ a, %s a * row a y = if y = .%s then 1 else 0 := by decide +kernel" % (wname, wname, x))
                FX.append((x + "_by_candidates", wname, ent["fixed_once_made"]))
            else:
                ent["fixed_once_made"] = None
        res["per_unknown"][x] = ent
        L.append("")
    # minimality of the candidates
    full = A + K
    for j in range(len(A), len(obs)):
        others = [full[a] for a in range(len(full)) if a != j]
        kj = next((v for v in kernel(others, n) if dot(full[j], v) != 0), None)
        cid = obs[j]["id"]
        if kj is None:
            res["needed"][cid] = "redundant: the other observations already fix what it fixes"
            continue
        res["needed"][cid] = "needed"
        kname = "n_%s" % cid
        L.append(vec_def(kname, names, kj, "A shift orthogonal to every listed observable except `%s`." % cid))
        L.append("theorem %s_orth : ∀ a, a ≠ .%s → qdot (row a) %s = 0 := by decide +kernel" % (kname, cid, kname))
        L.append("theorem %s_ne : qdot (row .%s) %s ≠ 0 := by decide +kernel" % (kname, cid, kname))
        ND.append((cid, kname))
    # directions no listed observation fixes
    dirs = kernel(full + C, n) if (full or C) else kernel([], n)
    for di, k in enumerate(dirs):
        xi = next(i for i, v in enumerate(k) if v != 0)
        res["directions_unfixed_after_candidates"].append({"direction": {names[i]: str(v) for i, v in enumerate(k) if v != 0}, "differs_in": names[xi]})
        kname = "d%d" % di
        L.append(vec_def(kname, names, k, "A direction that no listed observable and no constraint reads."))
        L.append("theorem %s_orth : (∀ o, qdot (row o) %s = 0) ∧ (∀ c, qdot (conRow c) %s = 0) := by decide +kernel" % (kname, kname, kname))
        UN.append(("dir%d_after_candidates" % di, kname, names[xi]))
    # non-vacuity: for every observed value and bound some point fits (dual vectors of anchors and constraints)
    M = A + C
    if M and rank(M, n) == len(M):
        m = len(M)
        G = [[dot(M[i], M[j]) for j in range(m)] for i in range(m)]
        aug = [G[i] + [F(int(i == j)) for j in range(m)] for i in range(m)]
        red, _ = rref(aug, 2 * m)
        Ginv = [r[m:] for r in red]
        X = [[sum(M[k][y] * Ginv[k][j] for k in range(m)) for j in range(m)] for y in range(n)]  # n x m
        lines = []
        for j, o in enumerate(anchors):
            for y in range(n):
                if X[y][j] != 0:
                    lines.append("  | .%s, .%s => %s" % (o["id"], names[y], q(X[y][j])))
        L.append("/-- Dual vectors of the anchors on file (zero for the candidates). -/")
        L.append("def U : Obs → Idx → ℚ\n%s\n  | _, _ => 0" % "\n".join(lines) if lines else "def U : Obs → Idx → ℚ := fun _ _ => 0")
        lines = []
        for j, c in enumerate(cons):
            for y in range(n):
                if X[y][len(A) + j] != 0:
                    lines.append("  | .%s, .%s => %s" % (c["id"], names[y], q(X[y][len(A) + j])))
        if cons:
            L.append("/-- Dual vectors of the constraints on file. -/")
            L.append("def W : Con → Idx → ℚ\n%s\n  | _, _ => 0" % "\n".join(lines))
        else:
            L.append("def W : Con → Idx → ℚ := fun e => nomatch e")
        L.append("theorem dual_ok : (∀ o, onFile o = true → ∀ o', qdot (row o) (U o') = if o' = o then 1 else 0) ∧\n"
                 "    (∀ o, onFile o = true → ∀ c, qdot (row o) (W c) = 0) ∧ (∀ c o', qdot (conRow c) (U o') = 0) ∧\n"
                 "    (∀ c c', qdot (conRow c) (W c') = if c' = c then 1 else 0) := by decide +kernel")
        L.append("/-- Non-vacuity: for EVERY observed value and every bound, some point fits all observed data. -/")
        L.append("theorem nonempty (v : Obs → ℝ) (b : Con → ℝ) : ∃ θ, Pilot.Fits.%s v b θ :=\n"
                 "  exists_fit row onFile conRow U W dual_ok.1 dual_ok.2.1 dual_ok.2.2.1 dual_ok.2.2.2 v b" % S)
        L.append("#print axioms Pilot.P.%s.nonempty" % S)
        res["nonempty"] = "proved for every observed value and bound: Pilot.P.%s.nonempty" % S
    elif not M:
        L.append("/-- Non-vacuity: with nothing on file, every point fits. -/")
        L.append("theorem nonempty (v : Obs → ℝ) (b : Con → ℝ) : ∃ θ, Pilot.Fits.%s v b θ :=\n"
                 "  ⟨fun _ => 0, fun o ho => by cases o <;> simp_all [onFile], fun c => nomatch c⟩" % S)
        res["nonempty"] = "nothing on file"
    else:
        res["nonempty"] = "NOT GENERATED: the anchors and constraints on file are linearly dependent; a written proof is needed"
    L.append("end Pilot.P.%s" % S)
    L.append("")
    # the theorems the guard reads
    L.append("namespace Pilot.Unfixed.%s" % S)
    L.append("open Pilot.P.%s" % S)
    for t in UN:
        if len(t) == 2:
            x, kname = t
            L.append("/-- `%s` is not yet fixed: every point that fits all observed data has a partner that fits them and\ndiffers in `%s`, whatever the observed values. -/" % (x, x))
            L.append("theorem %s (v : Obs → ℝ) (b : Con → ℝ) (θ : Idx → ℝ) (h : Pilot.Fits.%s v b θ) :\n"
                     "    ∃ θ', Pilot.Fits.%s v b θ' ∧ θ' .%s ≠ θ .%s :=\n"
                     "  ⟨θ + toReal %s, fits_shift v b θ h %s %s_orth.1 %s_orth.2, add_toReal_ne θ %s .%s (by decide +kernel)⟩"
                     % (x, S, S, x, x, kname, kname, kname, kname, kname, x))
        else:
            nm, kname, xi = t
            L.append("/-- A direction that no observation on file or named as a candidate fixes: the partner fits all observed\n"
                     "data, agrees on every listed observable, and differs in `%s`. -/" % xi)
            L.append("theorem %s (v : Obs → ℝ) (b : Con → ℝ) (θ : Idx → ℝ) (h : Pilot.Fits.%s v b θ) :\n"
                     "    ∃ θ', Pilot.Fits.%s v b θ' ∧ (∀ o, dot (row o) θ' = dot (row o) θ) ∧ θ' .%s ≠ θ .%s :=\n"
                     "  ⟨θ + toReal %s, fits_shift v b θ h %s (fun o _ => %s_orth.1 o) %s_orth.2,\n"
                     "   fun o => dot_add_of_qdot_zero _ _ (%s_orth.1 o) θ, add_toReal_ne θ %s .%s (by decide +kernel)⟩"
                     % (nm, S, S, xi, xi, kname, kname, kname, kname, kname, kname, xi))
    L.append("end Pilot.Unfixed.%s" % S)
    L.append("")
    L.append("namespace Pilot.Fixes.%s" % S)
    L.append("open Pilot.P.%s" % S)
    for nm, wname, used in FX:
        x = nm.replace("_by_candidates", "")
        hyps = " ".join("(h_%s : dot (row .%s) θ = dot (row .%s) θ')" % (u, u, u) for u in used)
        cases = "\n".join("    · exact %s" % ("h_" + o["id"] if o["id"] in used else "absurd rfl ha") for o in obs)
        L.append("/-- Two points that agree on %s agree on `%s`. -/" % (", ".join("`%s`" % u for u in used), x))
        L.append("theorem %s (θ θ' : Idx → ℝ) %s :\n    θ .%s = θ' .%s :=\n"
                 "  coord_fixed_of_combination row %s .%s %s_ok θ θ' (fun a ha => by\n    cases a\n%s)" % (nm, hyps, x, x, wname, x, wname, cases))
    L.append("end Pilot.Fixes.%s" % S)
    L.append("")
    L.append("namespace Pilot.Needed.%s" % S)
    L.append("open Pilot.P.%s" % S)
    for cid, kname in ND:
        L.append("/-- The observation `%s` cannot be dropped: a partner agrees on every other listed observable and differs on it. -/" % cid)
        L.append("theorem %s (θ : Idx → ℝ) :\n    (∀ a, a ≠ .%s → dot (row a) (θ + toReal %s) = dot (row a) θ) ∧ dot (row .%s) (θ + toReal %s) ≠ dot (row .%s) θ :=\n"
                 "  row_needed row .%s %s %s_orth %s_ne θ" % (cid, cid, kname, cid, kname, cid, cid, kname, kname, kname))
    L.append("end Pilot.Needed.%s" % S)
    L.append("")
    for t in [("Pilot.Unfixed.%s." % S) + (u[0]) for u in UN] + [("Pilot.Fixes.%s." % S) + f[0] for f in FX] + [("Pilot.Needed.%s." % S) + d[0] for d in ND]:
        L.append("#print axioms %s" % t)
    return "\n".join(L) + "\n", res


def run(cmd, log):
    env = dict(os.environ)
    env["PATH"] = ELAN + os.pathsep + env.get("PATH", "")
    if cmd[0] == "lake":
        exe = os.path.join(ELAN, "lake.exe")
        cmd = [exe if os.path.isfile(exe) else os.path.join(ELAN, "lake")] + cmd[1:]
    p = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    open(log, "w", encoding="utf-8").write(p.stdout + p.stderr)
    return p.returncode, p.stdout + p.stderr


def main():
    tab_path, out = sys.argv[1], sys.argv[2]
    os.makedirs(os.path.join(out, "logs"), exist_ok=True)
    raw = open(tab_path, "rb").read()
    tab = json.loads(raw.decode("utf-8"))
    tab["_file"] = os.path.basename(tab_path)
    tab["_sha"] = hashlib.sha256(raw).hexdigest()
    S = tab["system"]
    lean, res = generate(tab)
    mod = os.path.join(ROOT, "Pilot", "P", S + ".lean")
    open(mod, "w", encoding="utf-8", newline="\n").write(lean)
    rc, txt = run(["lake", "build", "Pilot.P.%s" % S], os.path.join(out, "logs", "build_%s.log" % S))
    errors = [ln for ln in txt.splitlines() if "error" in ln.lower() and "module system" not in ln][:12]
    res["lean_build_exit"] = rc
    res["lean_errors"] = errors
    if rc == 0:
        drv = os.path.join(ROOT, "Pilot", "P", "Read%s.lean" % S)
        deps = os.path.join(out, "deps_%s.json" % S).replace("\\", "/")
        open(drv, "w", encoding="utf-8", newline="\n").write(
            "import Pilot.Meta\nimport Pilot.P.Lemmas\nimport Pilot.P.%s\n\n#eval Pilot.Meta.writeDeps [`Pilot.P] \"%s\"\n" % (S, deps))
        run(["lake", "env", "lean", drv], os.path.join(out, "logs", "read_%s.log" % S))
        reg = os.path.join(out, "register_%s.json" % S)
        if not os.path.isfile(reg):
            json.dump({"track": "P", "leaves": []}, open(reg, "w", encoding="utf-8"), indent=1)
        g = subprocess.run([sys.executable, "-I", "-B", os.path.join(ROOT, "reports", "pilot", "scripts", "guard.py"), "audit", deps, reg],
                           capture_output=True, text=True, encoding="utf-8")
        res["guard_exit"] = g.returncode
        res["guard"] = g.stdout.strip().splitlines()[-1] if g.stdout.strip() else g.stderr[-300:]
        found = set()
        for ln in txt.splitlines():
            if "depends on axioms: [" in ln:
                found |= {a.strip() for a in ln.split("depends on axioms: [", 1)[1].rstrip("]").split(",")}
        res["axioms_outside_foundations"] = sorted(found - {"propext", "Classical.choice", "Quot.sound"})
    json.dump(res, open(os.path.join(out, "summary_%s.json" % S), "w", encoding="utf-8", newline="\n"), indent=1, ensure_ascii=False)
    # the table for the author
    T = ["# %s: which unknowns the observations on file fix, and what would fix the others" % S, "",
         "Generated by `gen_system.py` from `%s` (sha256 %s). Lean module `Pilot/P/%s.lean`, build exit %s, guard: %s." % (tab["_file"], tab["_sha"][:16], S, res.get("lean_build_exit"), res.get("guard", "not run")), "",
         "Ranks: anchors %d; anchors and constraints %d; anchors and candidates %d (of %d unknowns)." % (res["rank_anchors"], res["rank_anchors_constraints"], res["rank_with_candidates"], len(res["per_unknown"])), "",
         "| Unknown | Status | Theorem | Fixed once made (candidates) |", "|---|---|---|---|"]
    for x, e in res["per_unknown"].items():
        th = ("`Pilot.Fixes.%s.%s`" % (S, x)) if e["status"].startswith("fixed") else (("`Pilot.Unfixed.%s.%s`" % (S, x)) if e["status"] == "not yet fixed" else "written proof needed")
        fm = ", ".join(e.get("candidates_needed") or []) if e.get("fixed_once_made") else ("no listed observation fixes it" if not e["status"].startswith("fixed") else "")
        if e.get("fixed_once_made") and not e["status"].startswith("fixed"):
            th += " ; `Pilot.Fixes.%s.%s_by_candidates`" % (S, x)
        T.append("| %s | %s | %s | %s |" % (x, e["status"], th, fm))
    T += ["", "Candidates: " + ", ".join("%s (%s)" % (k, v) for k, v in res["needed"].items()), "",
          "Directions no listed observation fixes: %d." % len(res["directions_unfixed_after_candidates"])]
    open(os.path.join(out, "TABLE_%s.md" % S), "w", encoding="utf-8", newline="\n").write("\n".join(T) + "\n")
    nf = sum(1 for e in res["per_unknown"].values() if e["status"] == "not yet fixed")
    fx = sum(1 for e in res["per_unknown"].values() if e["status"].startswith("fixed"))
    print("%s: unknowns %d | fixed on file %d | not yet fixed %d | fixed once candidates made %d | directions left %d | lean exit %s | guard %s"
          % (S, n_ := len(res["per_unknown"]), fx, nf, sum(1 for e in res["per_unknown"].values() if e.get("fixed_once_made") and not e["status"].startswith("fixed")),
             len(res["directions_unfixed_after_candidates"]), res.get("lean_build_exit"), res.get("guard_exit")))
    for e in errors:
        print("  " + e)


if __name__ == "__main__":
    main()
