"""DELTA-1 review, part 2: the admitted extensions of the coherent form.

1. Verify, with random axially diagonal entrance and exit maps on the degree-one
   and degree-three middle pairs, the general formula
     F = (Sd+So)/2 + (Pd+Po)/8 - (Id-Io)/2
         + x [ (Sd-So)/2 - 5(Pd-Po)/8 + (Id+Io) ]
         + x^2 [ 3(Pd+Po)/8 + 3(Id-Io)/2 ]
         + x^3 [ 9(Pd-Po)/8 ]
   where Sd = mean |S_ii|^2, So = mean |S_ij|^2 (i != j), S_ij = beta1_i alpha1_j,
   Pd, Po likewise for degree three, Id = mean Re(conj S_ii P_ii), Io = mean
   Re(conj S_ij P_ij).  B1 and B3 are the page's matrices.
2. Degree one alone under any axially diagonal registration: c = 0 exactly.
3. Single unbalanced degree-three sector: F = A(1+3x^2) + B(9x^3-5x); minimax
   number of point errors at every set.
4. The page's scalar form fails above the peak; the extension with a second
   degree-one coupling (reflected channel identification) realizes every set:
   explicit amplitudes.
5. c / sigma_c at every set (c > 0 test, scale independent in sign).
"""

import csv
import json
import math
from collections import defaultdict
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
UNIT = HERE.parents[1]
PAVAN = UNIT.parent / "quarks" / "evidence" / "III-delta" / "pavan2001_TRIUMF_piplus_p_dsdo.csv"
OUT = HERE / "review_check2.json"


def B1(x):
    u, v = math.sqrt((1 + x) / 2), math.sqrt((1 - x) / 2)
    return np.array([[u, -v], [v, u]])


def B3(x):
    u, v = math.sqrt((1 + x) / 2), math.sqrt((1 - x) / 2)
    d, e = u * (u * u - 2 * v * v), v * (2 * u * u - v * v)
    return np.array([[d, -e], [e, d]])


def general_formula(S, P, x):
    Sd = (abs(S[0, 0]) ** 2 + abs(S[1, 1]) ** 2) / 2
    So = (abs(S[0, 1]) ** 2 + abs(S[1, 0]) ** 2) / 2
    Pd = (abs(P[0, 0]) ** 2 + abs(P[1, 1]) ** 2) / 2
    Po = (abs(P[0, 1]) ** 2 + abs(P[1, 0]) ** 2) / 2
    Id = (np.real(np.conj(S[0, 0]) * P[0, 0]) + np.real(np.conj(S[1, 1]) * P[1, 1])) / 2
    Io = (np.real(np.conj(S[0, 1]) * P[0, 1]) + np.real(np.conj(S[1, 0]) * P[1, 0])) / 2
    a = (Sd + So) / 2 + (Pd + Po) / 8 - (Id - Io) / 2
    b = (Sd - So) / 2 - 5 * (Pd - Po) / 8 + (Id + Io)
    c = 3 * (Pd + Po) / 8 + 3 * (Id - Io) / 2
    d = 9 * (Pd - Po) / 8
    return a + b * x + c * x * x + d * x ** 3, (a, b, c, d)


def check_general(rng, trials=2000):
    worst = 0.0
    for _ in range(trials):
        a1, b1, a3, b3 = (rng.standard_normal(2) + 1j * rng.standard_normal(2) for _ in range(4))
        S = np.outer(b1, a1)
        P = np.outer(b3, a3)
        for x in (-0.9, -0.3, 0.2, 0.7):
            A = np.diag(b1) @ B1(x) @ np.diag(a1) + np.diag(b3) @ B3(x) @ np.diag(a3)
            direct = (np.abs(A) ** 2).sum() / 2
            formula, _ = general_formula(S, P, x)
            worst = max(worst, abs(direct - formula) / max(1.0, abs(direct)))
    return worst


def check_degree_one_linear(rng, trials=500):
    # any number of coherent degree-one couplings, diagonal maps, diagonal readout weights
    worst = 0.0
    xs = np.linspace(-0.95, 0.95, 7)
    for _ in range(trials):
        k = rng.integers(1, 4)
        maps = [(rng.standard_normal(2) + 1j * rng.standard_normal(2), rng.standard_normal(2) + 1j * rng.standard_normal(2)) for _ in range(k)]
        rho = np.abs(rng.standard_normal(2))
        R = np.abs(rng.standard_normal(2))
        vals = []
        for x in xs:
            A = sum(np.diag(b) @ B1(x) @ np.diag(a) for a, b in maps)
            vals.append(float(sum(R[i] * abs(A[i, j]) ** 2 * rho[j] for i in range(2) for j in range(2))))
        coef = np.polyfit(xs, vals, 3)  # highest power first
        worst = max(worst, abs(coef[0]) + abs(coef[1]))
    return worst


def load_sets():
    groups = defaultdict(list)
    with PAVAN.open(encoding="utf-8-sig", newline="") as f:
        for r in csv.DictReader(f):
            if not r["dsigma_dOmega_cm_mb_per_sr"]:
                continue
            key = (float(r["T_pi_MeV"]), r["target"], r["arm_set_identified_by_this_agent"])
            groups[key].append((float(r["angle_cm_deg"]), float(r["dsigma_dOmega_cm_mb_per_sr"]), float(r["point_uncertainty_mb_per_sr"])))
    return {k: sorted(v) for k, v in sorted(groups.items())}


def minimax_linear(Phi, y, s):
    """min_t s.t. exists theta (with componentwise sign constraints >=0 handled by
    caller) |y - Phi theta| <= t s.  Two-constant family solved by a dense search
    on the ratio and a closed-form scale step."""
    raise NotImplementedError


def single_sector_minimax(pts):
    # F = A (1+3x^2) + B (9x^3 - 5x), with Pd, Po >= 0:  A = (Pd+Po)/8, B = (Pd-Po)/8
    # so |B| <= A.  Minimize the maximal standardized residual.
    th = np.array([p[0] for p in pts]); y = np.array([p[1] for p in pts]); s = np.array([p[2] for p in pts])
    x = np.cos(np.radians(th))
    f1 = 1 + 3 * x * x
    f2 = 9 * x ** 3 - 5 * x
    best = math.inf
    for rho in np.linspace(-1, 1, 4001):  # B = rho A
        g = f1 + rho * f2
        lo_t, hi_t = 0.0, 1e4
        for _ in range(80):
            t = (lo_t + hi_t) / 2
            lo = np.max((y - t * s) / g) if np.all(g > 0) else -math.inf
            hi = np.min((y + t * s) / g) if np.all(g > 0) else math.inf
            if np.any(g <= 0):
                # sign issues: skip this rho
                lo, hi = 1, 0
            if lo <= hi and hi > 0:
                hi_t = t
            else:
                lo_t = t
        best = min(best, hi_t)
    return best


def three_anchor(pts):
    th = [p[0] for p in pts]
    x = np.cos(np.radians(th))
    left, right = 0, len(pts) - 1
    mid = min(range(1, len(pts) - 1), key=lambda i: abs(x[i] - (x[left] + x[right]) / 2))
    idx = [left, mid, right]
    V = np.vstack([np.ones(3), x[idx], x[idx] ** 2]).T
    y = np.array([pts[i][1] for i in idx]); s = np.array([pts[i][2] for i in idx])
    Vi = np.linalg.inv(V)
    beta = Vi @ y
    cov = Vi @ np.diag(s * s) @ Vi.T
    return beta, cov


def reflected_witness(a, b, c):
    """Amplitudes s_plus (same identification), s_minus (reflected), p, all with
    p real > 0, s_minus real, s_plus real (cos phi = 1), realizing (a, b, c):
      a = sp^2 + sm^2 + p^2/4 - sm p
      b = 2 sp (p + sm)
      c = 3 p^2/4 + 3 sm p
    Solve by one-dimensional root finding in sm."""
    def resid(sm):
        # p from c: 3/4 p^2 + 3 sm p - c = 0
        p = (-3 * sm + math.sqrt(9 * sm * sm + 3 * c)) / 1.5
        sp = b / (2 * (p + sm))
        return sp * sp + sm * sm + p * p / 4 - sm * p - a, p, sp
    lo, hi = -2.0, 2.0
    rl, rh = resid(lo)[0], resid(hi)[0]
    # scan for a sign change
    grid = np.linspace(-3, 3, 6001)
    vals = [resid(g)[0] for g in grid]
    for g0, g1, v0, v1 in zip(grid[:-1], grid[1:], vals[:-1], vals[1:]):
        if v0 == 0 or v0 * v1 < 0:
            lo, hi = g0, g1
            break
    else:
        return None
    for _ in range(200):
        m = (lo + hi) / 2
        if resid(lo)[0] * resid(m)[0] <= 0:
            hi = m
        else:
            lo = m
    sm = (lo + hi) / 2
    r, p, sp = resid(sm)
    # verify by the general formula with explicit scalar maps
    S_plus = sp * np.ones((2, 2))
    xs = np.linspace(-0.95, 0.95, 5)
    errs = []
    for x in xs:
        Rf = np.diag([1.0, -1.0])
        A = sp * B1(x) + sm * (Rf @ B1(x) @ Rf) + p * B3(x)
        errs.append(abs((np.abs(A) ** 2).sum() / 2 - (a + b * x + c * x * x)))
    return dict(s_plus=sp, s_minus=sm, p=p, check_max_abs_err=float(max(errs)),
                Re_sminus_p=sm * p)


def main():
    rng = np.random.default_rng(7)
    out = {}
    out["general_formula_max_rel_err"] = check_general(rng)
    out["degree_one_only_max_quadratic_and_cubic_coeff"] = check_degree_one_linear(rng)
    rows = []
    for key, pts in load_sets().items():
        beta, cov = three_anchor(pts)
        a, b, c = beta
        w = reflected_witness(a, b, c)
        rows.append(dict(set=list(key), c=float(c), c_sigma=float(math.sqrt(cov[2, 2])), c_over_sigma=float(c / math.sqrt(cov[2, 2])),
                         single_unbalanced_degree3_minimax_sigmas=float(single_sector_minimax(pts)),
                         reflected_extension_witness=w))
    out["sets"] = rows
    OUT.write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    print("general formula max rel err", out["general_formula_max_rel_err"])
    print("degree-one-only max |x^3|+|x^2| coefficient", out["degree_one_only_max_quadratic_and_cubic_coeff"])
    for r in rows:
        w = r["reflected_extension_witness"]
        print(r["set"], f"c/sig={r['c_over_sigma']:.1f}", f"single-deg3 minimax={r['single_unbalanced_degree3_minimax_sigmas']:.2f}",
              "witness" if w else "none", (f"s+={w['s_plus']:.3f} s-={w['s_minus']:.3f} p={w['p']:.3f} err={w['check_max_abs_err']:.1e}" if w else ""))


if __name__ == "__main__":
    main()
