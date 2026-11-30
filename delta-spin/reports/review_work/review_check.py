"""DELTA-1 independent review check (reviewer's own route).

Part A: the turn on the k=1 harmonics of degree 1, 3 and 5 by direct
substitution of (z,w) -> (u z + v w, -v z + u w) into harmonic polynomials
found from the Laplacian, with the exact Haar inner product of monomials on
the unit three-sphere.  No textbook rotation matrix is used.

Part B: the Pavan rows: hash check, the 18 sets, the three-anchor inverse by
a direct linear solve, its covariance, c/a with the full covariance, a Monte
Carlo check, the angle sensitivity, the effect of a common scale, and a
six-row weighted least-squares cross-check of the anchor choice.

Part C: pure-shape minimax tests (how many quoted point errors a single
common scale needs), with the angle extrema over +-0.1 degree, for the flat,
the (1+3x^2) and the degree-five middle-pair shapes.

Part D: the scalar coherent two-amplitude form of README section 3 at every
set: |s|^2 = a - c/3 and the realizability margin, with point errors, and
the minimax number of point errors needed by any realizable member.

Part E: the peak LH2 witnesses printed on the page.

Run: python -I -B review_check.py  (from any directory).
"""

import csv
import hashlib
import itertools
import json
import math
import re
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
UNIT = HERE.parents[1]
EVID = UNIT.parent / "quarks" / "evidence" / "III-delta"
PAVAN = EVID / "pavan2001_TRIUMF_piplus_p_dsdo.csv"
OUT = HERE / "review_check.json"
DANG = 0.1  # degrees


# ---------------------------------------------------------------- Part A
# Polynomials in (z, w, zb, wb) as dict {(a,b,c,d): complex}.

def pmul(p, q):
    r = defaultdict(complex)
    for (e1, c1) in p.items():
        for (e2, c2) in q.items():
            r[tuple(x + y for x, y in zip(e1, e2))] += c1 * c2
    return {k: v for k, v in r.items() if abs(v) > 1e-15}


def padd(p, q, s=1.0):
    r = defaultdict(complex, p)
    for k, v in q.items():
        r[k] += s * v
    return {k: v for k, v in r.items() if abs(v) > 1e-15}


def ppow(p, n):
    r = {(0, 0, 0, 0): 1.0}
    for _ in range(n):
        r = pmul(r, p)
    return r


def haar_monomial(a, b, c, d):
    # integral of z^a w^b zb^c wb^d over the unit S^3, normalized Haar.
    if a != c or b != d:
        return 0.0
    return math.factorial(a) * math.factorial(b) / math.factorial(a + b + 1)


def inner(p, q):
    # <p, q> = integral conj(p) q
    s = 0.0
    for (a, b, c, d), cp in p.items():
        for (a2, b2, c2, d2), cq in q.items():
            # conj(z^a w^b zb^c wb^d) = z^c w^d zb^a wb^b
            s += np.conj(cp) * cq * haar_monomial(c + a2, d + b2, a + c2, b + d2)
    return s


def laplacian(p):
    # (d_z d_zb + d_w d_wb) p
    r = defaultdict(complex)
    for (a, b, c, d), v in p.items():
        if a > 0 and c > 0:
            r[(a - 1, b, c - 1, d)] += v * a * c
        if b > 0 and d > 0:
            r[(a, b - 1, c, d - 1)] += v * b * d
    return {k: v for k, v in r.items() if abs(v) > 1e-15}


def harmonic_with_character(p, q, chi):
    """Harmonic polynomials of bidegree (p in z,w ; q in zb,wb) whose axial
    character under (z,w)->(h z, hb w) is h^chi.  Returns an orthonormal list."""
    monos = [(a, p - a, c, q - c) for a in range(p + 1) for c in range(q + 1)
             if a - (p - a) - c + (q - c) == chi]
    # Laplacian matrix on these monomials
    images = [laplacian({m: 1.0}) for m in monos]
    keys = sorted({k for im in images for k in im})
    if keys:
        L = np.array([[im.get(k, 0.0) for im in images] for k in keys], dtype=complex)
        _, sv, vh = np.linalg.svd(L)
        rank = int((sv > 1e-10).sum())
        null = vh[rank:].conj()
    else:
        null = np.eye(len(monos), dtype=complex)
    basis = []
    for vec in null:
        poly = {m: complex(c) for m, c in zip(monos, vec) if abs(c) > 1e-14}
        for b in basis:
            poly = padd(poly, b, -inner(b, poly))
        n = math.sqrt(abs(inner(poly, poly)))
        if n > 1e-12:
            basis.append({k: v / n for k, v in poly.items()})
    return basis


def turn(poly, u, v):
    Z = {(1, 0, 0, 0): u, (0, 1, 0, 0): v}
    W = {(1, 0, 0, 0): -v, (0, 1, 0, 0): u}
    ZB = {(0, 0, 1, 0): u, (0, 0, 0, 1): v}
    WB = {(0, 0, 1, 0): -v, (0, 0, 0, 1): u}
    out = {}
    for (a, b, c, d), coef in poly.items():
        term = pmul(pmul(ppow(Z, a), ppow(W, b)), pmul(ppow(ZB, c), ppow(WB, d)))
        out = padd(out, {k: coef * val for k, val in term.items()})
    return out


def sector(ell):
    p, q = (ell - 1) // 2, (ell + 1) // 2  # k = q - p = 1
    chars = list(range(-ell, ell + 1, 2))
    vecs = {}
    for chi in chars:
        b = harmonic_with_character(p, q, chi)
        assert len(b) == 1, (ell, chi, len(b))
        vecs[chi] = b[0]
    return vecs


def block(ell, theta):
    vecs = sector(ell)
    u, v = math.cos(theta / 2), math.sin(theta / 2)
    chars = sorted(vecs)
    D = np.zeros((len(chars), len(chars)), dtype=complex)
    for j, cj in enumerate(chars):
        t = turn(vecs[cj], u, v)
        for i, ci in enumerate(chars):
            D[i, j] = inner(vecs[ci], t)
    return chars, D


def part_a():
    res = {}
    xs = np.linspace(-0.95, 0.95, 9)
    mats = {}
    for ell in (1, 3, 5):
        rows = []
        for x in xs:
            th = math.acos(x)
            chars, D = block(ell, th)
            mid = [chars.index(-1), chars.index(1)]
            Dm = D[np.ix_(mid, mid)]
            unitary_err = float(np.abs(D.conj().T @ D - np.eye(len(chars))).max())
            share_mid = float((np.abs(Dm) ** 2).sum() / 2)  # unpolarized middle in, middle out
            share_all = float((np.abs(D[:, mid]) ** 2).sum() / 2)  # middle in, every component out
            uniform = float((np.abs(Dm) ** 2).sum() / len(chars)) if True else None
            rows.append(dict(x=float(x), unitary_err=unitary_err, middle_share=share_mid,
                             all_component_share=share_all,
                             uniform_ensemble_middle_readout=float((np.abs(D[mid, :]) ** 2).sum() / len(chars)),
                             middle_block=[[complex(Dm[0, 0]).real, complex(Dm[0, 1]).real],
                                           [complex(Dm[1, 0]).real, complex(Dm[1, 1]).real]]))
            mats[(ell, float(x))] = Dm
        # polynomial in x of the middle share (degree <= ell-? ; solve exactly by lstsq)
        V = np.vander(xs, 6, increasing=True)
        coef = np.linalg.lstsq(V, np.array([r["middle_share"] for r in rows]), rcond=None)[0]
        res[f"degree_{ell}"] = dict(rows=rows, middle_share_poly_coeffs_x0_to_x5=[float(c) for c in coef])
    # Checks against the page for degree three
    chk = []
    for x in xs:
        th = math.acos(x)
        u, v = math.cos(th / 2), math.sin(th / 2)
        d, e = u * (u * u - 2 * v * v), v * (2 * u * u - v * v)
        Dm = mats[(3, float(x))]
        chk.append(dict(x=float(x), page_d=d, page_e=e, block=[[Dm[0, 0].real, Dm[0, 1].real], [Dm[1, 0].real, Dm[1, 1].real]],
                        share=(abs(Dm) ** 2).sum() / 2, page_share=(1 + 3 * x * x) / 4))
    res["degree_3_vs_page"] = [dict(x=c["x"], page_d=c["page_d"], page_e=c["page_e"],
                                    block=[[float(a) for a in r] for r in c["block"]],
                                    share=float(c["share"]), page_share=c["page_share"]) for c in chk]
    # Interference polynomials for the scalar coherent sum s*B1 + p*B3, and with
    # the reflected channel identification diag(1,-1) B1 diag(1,-1).
    inter_same, inter_refl, inter_35 = [], [], []
    for x in xs:
        B1 = mats[(1, float(x))]
        B3 = mats[(3, float(x))]
        B5 = mats[(5, float(x))]
        R = np.diag([1.0, -1.0])
        inter_same.append(float(np.real(np.trace(B1.conj().T @ B3))) )  # sum_ij B1_ij B3_ij (real)
        inter_refl.append(float(np.real(np.trace((R @ B1 @ R).conj().T @ B3))))
        inter_35.append(float(np.real(np.trace(B3.conj().T @ B5))))
    V = np.vander(xs, 6, increasing=True)
    res["interference_B1_B3_same_identification_coeffs"] = [float(c) for c in np.linalg.lstsq(V, np.array(inter_same) / 2, rcond=None)[0]]
    res["interference_B1_B3_reflected_identification_coeffs"] = [float(c) for c in np.linalg.lstsq(V, np.array(inter_refl) / 2, rcond=None)[0]]
    res["interference_B3_B5_same_identification_coeffs"] = [float(c) for c in np.linalg.lstsq(V, np.array(inter_35) / 2, rcond=None)[0]]
    res["note"] = ("middle_share = (1/2) sum over the 2x2 middle block |D|^2 (unpolarized middle incidence, "
                   "middle readout). Interference coefficients are those of (1/2) sum_ij Re(conj(B1_ij) B3_ij), "
                   "i.e. F = |s|^2 f1 + |p|^2 f3 + 2 Re(conj(s) p) * poly.")
    return res


# ---------------------------------------------------------------- Part B

def load():
    manifest = (EVID / "MANIFEST.txt").read_text(encoding="utf-8-sig")
    want = None
    for line in manifest.splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if m and m.group(2) == PAVAN.name:
            want = m.group(1)
    got = hashlib.sha256(PAVAN.read_bytes()).hexdigest()
    assert want == got, "Pavan hash mismatch"
    groups = defaultdict(list)
    with PAVAN.open(encoding="utf-8-sig", newline="") as f:
        for line, r in enumerate(csv.DictReader(f), start=2):
            if not r["dsigma_dOmega_cm_mb_per_sr"]:
                continue
            key = (float(r["T_pi_MeV"]), r["target"], r["detection"], r["arm_set_identified_by_this_agent"])
            groups[key].append(dict(line=line, th=float(r["angle_cm_deg"]), y=float(r["dsigma_dOmega_cm_mb_per_sr"]),
                                    s=float(r["point_uncertainty_mb_per_sr"]),
                                    norm=float(r["normalization_uncertainty_percent"]) / 100))
    for k in groups:
        groups[k].sort(key=lambda p: p["th"])
    return got, groups


def anchors_of(pts):
    xs = [math.cos(math.radians(p["th"])) for p in pts]
    left, right = 0, len(pts) - 1
    mid = min(range(1, len(pts) - 1), key=lambda i: abs(xs[i] - (xs[left] + xs[right]) / 2))
    return [left, mid, right]


def three_anchor(pts, idx, thetas=None, ys=None):
    th = [pts[i]["th"] for i in idx] if thetas is None else thetas
    y = np.array([pts[i]["y"] for i in idx] if ys is None else ys)
    x = np.cos(np.radians(th))
    V = np.vstack([np.ones(3), x, x * x]).T
    beta = np.linalg.solve(V, y)
    Vi = np.linalg.inv(V)
    S = np.diag([pts[i]["s"] ** 2 for i in idx])
    cov = Vi @ S @ Vi.T
    return beta, cov, Vi


def ratio_sigma(beta, cov):
    a, b, c = beta
    g = np.array([-c / a ** 2, 0.0, 1 / a])
    return float(math.sqrt(g @ cov @ g)), float(math.sqrt((cov[2, 2] / c ** 2 + cov[0, 0] / a ** 2)) * c / a)


def angle_effect_ratio(pts, idx):
    # first-order worst case: shift each anchor angle by +-0.1 deg independently
    base, _, _ = three_anchor(pts, idx)
    r0 = base[2] / base[0]
    worst = 0.0
    exact_extremes = []
    for signs in itertools.product((-1, 1), repeat=3):
        th = [pts[i]["th"] + s * DANG for i, s in zip(idx, signs)]
        b, _, _ = three_anchor(pts, idx, thetas=th)
        exact_extremes.append(b[2] / b[0] - r0)
    return float(max(abs(d) for d in exact_extremes))


def six_row_wls(pts):
    x = np.cos(np.radians([p["th"] for p in pts]))
    y = np.array([p["y"] for p in pts])
    s = np.array([p["s"] for p in pts])
    V = np.vstack([np.ones_like(x), x, x * x]).T
    W = np.diag(1 / s ** 2)
    cov = np.linalg.inv(V.T @ W @ V)
    beta = cov @ V.T @ W @ y
    chi2 = float(((y - V @ beta) / s) @ ((y - V @ beta) / s))
    return beta, cov, chi2, len(pts) - 3


def fbounds(f, th):
    lo, hi = math.radians(th - DANG), math.radians(th + DANG)
    vals = [f(math.cos(lo)), f(math.cos(hi))]
    if math.cos(hi) <= 0 <= math.cos(lo):
        vals.append(f(0.0))
    return min(vals), max(vals)


def minimax_scale(pts, f, with_angle=True):
    # smallest t such that one K puts every y_i within t sigma_i (angle extrema allowed)
    def feasible(t):
        lo, hi = -math.inf, math.inf
        for p in pts:
            fmin, fmax = fbounds(f, p["th"]) if with_angle else (f(math.cos(math.radians(p["th"]))),) * 2
            lo = max(lo, (p["y"] - t * p["s"]) / fmax)
            hi = min(hi, (p["y"] + t * p["s"]) / fmin)
        return lo <= hi
    a, b = 0.0, 1e4
    for _ in range(200):
        m = (a + b) / 2
        if feasible(m):
            b = m
        else:
            a = m
    return b, feasible(1.0)


def fractional_bound(pts, f):
    lower = max((p["y"] - p["s"]) / fbounds(f, p["th"])[1] for p in pts)
    upper = min((p["y"] + p["s"]) / fbounds(f, p["th"])[0] for p in pts)
    q = [p["y"] / f(math.cos(math.radians(p["th"]))) for p in pts]
    return max(0.0, (lower - upper) / (lower + upper)), (max(q) - min(q)) / (max(q) + min(q))


def coherent_minimax(pts, beta0):
    """min over realizable (A>=0,P>=0,R^2<=AP) of max_i |y_i - F(x_i)|/s_i,
    F = A + P(1+3x^2)/4 + 2 R x, at the printed angles."""
    x = np.cos(np.radians([p["th"] for p in pts]))
    y = np.array([p["y"] for p in pts])
    s = np.array([p["s"] for p in pts])
    P0 = max(4 * beta0[2] / 3, 1e-6)
    best = (math.inf, None)

    def best_A(P, R):
        g = P * (1 + 3 * x * x) / 4 + 2 * R * x
        r = y - g
        Amin = R * R / P
        # minimize max |r_i - A|/s_i over A >= Amin
        lo_t, hi_t = 0.0, 1e3
        for _ in range(80):
            t = (lo_t + hi_t) / 2
            L = np.max(r - t * s)
            U = np.min(r + t * s)
            if max(L, Amin) <= U:
                hi_t = t
            else:
                lo_t = t
        return hi_t

    for scale in (0.5, 0.1, 0.02, 0.004):
        Pc, Rc = (P0, beta0[1] / 2) if best[1] is None else best[1]
        for P in np.linspace(Pc * (1 - scale), Pc * (1 + scale), 41):
            if P <= 0:
                continue
            for R in np.linspace(Rc - scale * 10, Rc + scale * 10, 41):
                t = best_A(P, R)
                if t < best[0]:
                    best = (t, (P, R))
    return best[0], best[1]


def part_b_to_e(groups):
    sets = []
    for key, pts in sorted(groups.items()):
        E, target, det, arm = key
        idx = anchors_of(pts)
        beta, cov, Vi = three_anchor(pts, idx)
        a, b, c = beta
        r = c / a
        sig_full, sig_nocov = ratio_sigma(beta, cov)
        ang = angle_effect_ratio(pts, idx)
        # common scale: multiply all y by (1+eps): ratio unchanged
        beta_s, _, _ = three_anchor(pts, idx, ys=[1.025 * pts[i]["y"] for i in idx])
        scale_change = float(beta_s[2] / beta_s[0] - r)
        # Monte Carlo
        rng = np.random.default_rng(12345)
        ys = np.array([pts[i]["y"] for i in idx])
        ss = np.array([pts[i]["s"] for i in idx])
        draws = ys + rng.standard_normal((200000, 3)) * ss
        B = draws @ Vi.T
        rr = B[:, 2] / B[:, 0]
        # six-row cross-check
        bw, cw, chi2, dof = six_row_wls(pts)
        rw = bw[2] / bw[0]
        gw = np.array([-bw[2] / bw[0] ** 2, 0, 1 / bw[0]])
        # coherent scalar form
        s2 = a - c / 3
        gs2 = np.array([1, 0, -1 / 3])
        margin = a - c / 3 - 3 * b * b / (16 * c)
        gm = np.array([1, -3 * b / (8 * c), -1 / 3 + 3 * b * b / (16 * c * c)])
        s2w = bw[0] - bw[2] / 3
        marg_w = bw[0] - bw[2] / 3 - 3 * bw[1] ** 2 / (16 * bw[2])
        gmw = np.array([1, -3 * bw[1] / (8 * bw[2]), -1 / 3 + 3 * bw[1] ** 2 / (16 * bw[2] ** 2)])
        bound = 3 / (1 + 9 * b * b / (16 * c * c))
        cm_t, _ = coherent_minimax(pts, beta)
        # pure shapes
        flat = lambda x: 1.0
        cubic = lambda x: 1 + 3 * x * x
        t_flat, ok_flat = minimax_scale(pts, flat)
        t_cub, ok_cub = minimax_scale(pts, cubic)
        fr_flat = fractional_bound(pts, flat)
        fr_cub = fractional_bound(pts, cubic)
        sets.append(dict(
            energy=E, target=target, detection=det, arm=arm, n=len(pts),
            anchors_deg=[pts[i]["th"] for i in idx], abc=[float(a), float(b), float(c)],
            abc_point_sigma=[float(math.sqrt(cov[i, i])) for i in range(3)],
            corr_ac=float(cov[0, 2] / math.sqrt(cov[0, 0] * cov[2, 2])),
            c_over_a=float(r), c_over_a_sigma_full_cov=sig_full, c_over_a_sigma_ignoring_cov=sig_nocov,
            c_over_a_mc_mean=float(rr.mean()), c_over_a_mc_sd=float(rr.std()),
            c_over_a_angle_worst_exact=ang, c_over_a_change_under_common_scale=scale_change,
            pull_from_3=float((r - 3) / sig_full), pull_from_0=float(r / sig_full),
            b_over_sigma=float(b / math.sqrt(cov[1, 1])),
            six_row_abc=[float(v) for v in bw], six_row_c_over_a=float(rw),
            six_row_c_over_a_sigma=float(math.sqrt(gw @ cw @ gw)), six_row_chi2=chi2, six_row_dof=dof,
            coherent_s2=float(s2), coherent_s2_sigma=float(math.sqrt(gs2 @ cov @ gs2)),
            coherent_margin=float(margin), coherent_margin_sigma=float(math.sqrt(gm @ cov @ gm)),
            coherent_margin_six_row=float(marg_w), coherent_margin_six_row_sigma=float(math.sqrt(gmw @ cw @ gmw)),
            coherent_s2_six_row=float(s2w),
            c_over_a_upper_bound_scalar_coherent=float(bound),
            coherent_minimax_sigmas=float(cm_t),
            flat_minimax_sigmas=t_flat, flat_one_sigma_interval_nonempty=ok_flat,
            cubic_minimax_sigmas=t_cub, cubic_one_sigma_interval_nonempty=ok_cub,
            flat_fraction_with_errors=fr_flat[0], flat_fraction_central=fr_flat[1],
            cubic_fraction_with_errors=fr_cub[0], cubic_fraction_central=fr_cub[1],
        ))
    return sets


def degree5_shape(part_a_res):
    coef = part_a_res["degree_5"]["middle_share_poly_coeffs_x0_to_x5"]
    return lambda x: sum(c * x ** k for k, c in enumerate(coef))


def part_e(groups):
    pk = [g for k, g in groups.items() if k[0] == 193.15 and k[1] == "LH2"][0]
    by = {p["th"]: p for p in pk}
    # nominal square bound: rows 74.8, 110.9, 129.0 ; functional a - b/20 - 0.33 c
    th = [74.8, 110.9, 129.0]
    x = np.cos(np.radians(th))
    V = np.vstack([np.ones(3), x, x * x]).T
    w = np.array([1, -1 / 20, -0.33]) @ np.linalg.inv(V)
    upper = float(sum(wi * by[t]["y"] + abs(wi) * by[t]["s"] for wi, t in zip(w, th)))
    # the page's witness
    a, b, c = 7.606851, 2.854708, 22.258958
    shifts = {74.8: -0.1, 110.9: -0.1, 129.0: 0.1}
    rows = []
    for t, p in sorted(by.items()):
        xx = math.cos(math.radians(t + shifts.get(t, 0.0)))
        rows.append(dict(theta=t, shift=shifts.get(t, 0.0), resid=a + b * xx + c * xx * xx - p["y"], sigma=p["s"]))
    margin = a - c / 3 - 3 * b * b / (16 * c)
    # Check also: is the witness reachable with angle shifts only at the three rows,
    # and do all six rows sit within one point error?
    ok = all(abs(r["resid"]) <= r["sigma"] + 1e-9 for r in rows)
    return dict(square_weights=[float(v) for v in w], square_upper=upper,
                witness_rows=rows, witness_margin=margin, witness_all_within_one_sigma=ok)


def main():
    out = {}
    A = part_a()
    out["part_a_harmonics"] = A
    digest, groups = load()
    out["pavan_sha256"] = digest
    out["n_sets"] = len(groups)
    out["n_values"] = sum(len(v) for v in groups.values())
    sets = part_b_to_e(groups)
    f5 = degree5_shape(A)
    for s, (key, pts) in zip(sets, sorted(groups.items())):
        t5, ok5 = minimax_scale(pts, f5)
        s["degree5_minimax_sigmas"] = t5
        s["degree5_one_sigma_interval_nonempty"] = ok5
        # quadratic descriptor of the pure degree-five shape over this set's angles
        x = np.cos(np.radians([p["th"] for p in pts]))
        idx = anchors_of(pts)
        V = np.vstack([np.ones(3), x[idx], x[idx] ** 2]).T
        b5 = np.linalg.solve(V, np.array([f5(xx) for xx in x[idx]]))
        s["degree5_quadratic_descriptor_c_over_a"] = float(b5[2] / b5[0])
    out["sets"] = sets
    out["peak_witness_checks"] = part_e(groups)
    # Compare with compare.json
    cj = json.loads((UNIT / "reports" / "compare.json").read_text(encoding="utf-8"))
    diffs = []
    for s in cj["sets"]:
        mine = [m for m in sets if m["energy"] == s["energy_MeV"] and m["target"] == s["target"]
                and m["detection"] == s["detection"] and m["arm"] == s["arm_set"]][0]
        diffs.append(dict(set=[s["energy_MeV"], s["target"], s["arm_set"]],
                          abc_diff=max(abs(u - v) for u, v in zip(mine["abc"], s["quadratic"]["abc"])),
                          sigma_diff=max(abs(u - v) for u, v in zip(mine["abc_point_sigma"], s["quadratic"]["point_sigma"])),
                          flat_frac_diff=abs(mine["flat_fraction_with_errors"] - s["degree_one"]["fractional_remainder_lower_bound_with_errors"]),
                          cubic_frac_diff=abs(mine["cubic_fraction_with_errors"] - s["degree_three"]["fractional_remainder_lower_bound_with_errors"]),
                          codex_flat_compatible=s["degree_one"]["compatible_with_point_and_angle_intervals"],
                          codex_cubic_compatible=s["degree_three"]["compatible_with_point_and_angle_intervals"],
                          codex_margin=s["quadratic"]["coherent_inverse"].get("phase_feasibility_margin", {}).get("value"),
                          codex_realizable=s["quadratic"]["coherent_inverse"]["central_coefficients_realizable"]))
    out["compare_json_agreement"] = diffs
    OUT.write_text(json.dumps(out, indent=1, default=lambda o: str(o)) + "\n", encoding="utf-8")
    # brief console summary
    print("sets", len(sets), "values", out["n_values"])
    print("max abc diff vs compare.json", max(d["abc_diff"] for d in diffs),
          "max sigma diff", max(d["sigma_diff"] for d in diffs))
    hdr = ("E", "tgt", "arm", "c/a", "sig", "sig_nocov", "ang", "pull3", "b/sb", "s2", "+-", "margin", "+-", "cohMM", "flatMM", "cubMM", "d5MM", "6row c/a", "chi2")
    print(*hdr, sep="\t")
    for s in sets:
        print(s["energy"], s["target"][:6], s["arm"][:6], f"{s['c_over_a']:.3f}", f"{s['c_over_a_sigma_full_cov']:.3f}",
              f"{s['c_over_a_sigma_ignoring_cov']:.3f}", f"{s['c_over_a_angle_worst_exact']:.3f}", f"{s['pull_from_3']:+.2f}",
              f"{s['b_over_sigma']:+.1f}", f"{s['coherent_s2']:+.3f}", f"{s['coherent_s2_sigma']:.3f}",
              f"{s['coherent_margin']:+.3f}", f"{s['coherent_margin_sigma']:.3f}", f"{s['coherent_minimax_sigmas']:.2f}",
              f"{s['flat_minimax_sigmas']:.1f}", f"{s['cubic_minimax_sigmas']:.2f}", f"{s['degree5_minimax_sigmas']:.2f}",
              f"{s['six_row_c_over_a']:.3f}", f"{s['six_row_chi2']:.2f}", sep="\t")


if __name__ == "__main__":
    main()
