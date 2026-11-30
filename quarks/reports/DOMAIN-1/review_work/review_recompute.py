"""DOMAIN-1 review: the reviewer's own recomputations, by routes independent of numeric_check.py.

Run with: python -I -B review_recompute.py
Standard library only. Exact arithmetic (fractions) where the claim is a lattice statement;
floating point with explicit tolerances where the claim is an integral or a complex return.
"""

import cmath
import itertools
import json
import math
import random
from fractions import Fraction as F

TOL = 1e-10
random.seed(20261130)


def is_int(x):
    return F(x).denominator == 1


# ---------------------------------------------------------------- Gauss-Legendre quadrature
def legendre_nodes(n):
    """Nodes and weights of n-point Gauss-Legendre on [-1, 1], by Newton iteration."""
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        xs.append(x)
        ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws


def gl_integrate(f, a, b, n):
    xs, ws = legendre_nodes(n)
    h = (b - a) / 2
    c = (a + b) / 2
    return h * math.fsum(w * f(c + h * x) for x, w in zip(xs, ws))


# ---------------------------------------------------------------- QS-05 flavour wave, own route
def flavour_setup(I, v, L, Q):
    w = lambda n: n * math.pi * v / L
    A1 = math.sqrt(2 * (2 * Q / 3) / (I * w(1)))
    A2 = math.sqrt(2 * (Q / 3) / (I * w(2)))
    return w, {1: A1, 2: A2}


def wave_fields(modes, w, L, v, tau, xi, delta):
    u = ut = ux = 0.0
    for n, A in modes.items():
        ph = w(n) * tau + delta[n]
        prof = math.sqrt(2) * math.sin(n * math.pi * xi / L)
        dprof = math.sqrt(2) * (n * math.pi / L) * math.cos(n * math.pi * xi / L)
        u += A * math.cos(ph) * prof
        ut += -A * w(n) * math.sin(ph) * prof
        ux += A * math.cos(ph) * dprof
    return u, ut, ux


def wave_energy_quadrature(I, v, L, modes, w, tau, delta, npts):
    def dens(xi):
        _, ut, ux = wave_fields(modes, w, L, v, tau, xi, delta)
        return ut * ut + v * v * ux * ux
    return I / 2 * (1 / L) * gl_integrate(dens, 0.0, L, npts)


def recompute_flavour():
    out = {}
    I, v, L, s = 1.7, 2.3, 1.9, 1.3
    # (a) modal actions and E/omega_1 by quadrature, at the first positive up step and others
    rows = []
    worst_action = worst_energy = worst_return = 0.0
    for m in (1, 2, 3, 4, 7):
        Q = 0.75 * m * s
        w, modes = flavour_setup(I, v, L, Q)
        J1 = I * w(1) * modes[1] ** 2 / 2
        J2 = I * w(2) * modes[2] ** 2 / 2
        worst_action = max(worst_action, abs(J1 - 2 * Q / 3), abs(J2 - Q / 3))
        for _ in range(3):
            delta = {1: random.uniform(-3, 3), 2: random.uniform(-3, 3)}
            tau = random.uniform(-5, 5)
            E = wave_energy_quadrature(I, v, L, modes, w, tau, delta, 40)
            worst_energy = max(worst_energy, abs(E / w(1) - 4 * Q / 3))
            T = 2 * math.pi / w(1)
            for xi in (0.13 * L, 0.5 * L, 0.91 * L):
                u0 = wave_fields(modes, w, L, v, tau, xi, delta)[0]
                up = wave_fields(modes, w, L, v, tau + T, xi, delta)[0]
                um = wave_fields(modes, w, L, v, tau - T, xi, delta)[0]
                worst_return = max(worst_return, abs(up - u0), abs(um - u0))
        rows.append({"m": m, "Q_F_over_s": str(F(3 * m, 4)), "J1_over_s": round(J1 / s, 12),
                     "J2_over_s": round(J2 / s, 12)})
    out["constants"] = {"I": I, "v": v, "L": L, "s_F": s}
    out["modal_actions"] = {"route": "J_n = I w_n A_n^2 / 2 with A_n from the shares, non-unit constants",
                            "value_max_error": worst_action, "target": "2Q_F/3 and Q_F/3",
                            "pass": worst_action < TOL, "rows": rows}
    out["energy_by_quadrature"] = {
        "route": "40-point Gauss-Legendre of I/2 (1/L) int (u_t^2 + v^2 u_xi^2), random phases and clock readings",
        "value_max_error_of_E_over_omega1_minus_4Q_over_3": worst_energy,
        "target": "E_F/omega_1 = 4 Q_F / 3", "pass": worst_energy < 1e-9}
    out["time_repeat"] = {"route": "u(tau +- 2pi/omega_1, xi) - u(tau, xi) at three places",
                          "value_max_abs": worst_return, "target": 0, "pass": worst_return < 1e-9}

    # (b) a general three-mode wave: E/omega_1 = sum n J_n by quadrature
    w = lambda n: n * math.pi * v / L
    modes = {1: 0.37, 3: 0.21, 4: 0.12}
    delta = {1: 0.4, 3: -1.1, 4: 2.2}
    E = wave_energy_quadrature(I, v, L, modes, w, 0.77, delta, 60)
    weighted = sum(n * I * w(n) * A ** 2 / 2 for n, A in modes.items())
    out["three_mode_energy"] = {"route": "60-point Gauss-Legendre, modes {1,3,4}",
                                "value": E / w(1), "target": weighted,
                                "pass": abs(E / w(1) - weighted) < 1e-9}

    # (c) lattices in units of s (exact)
    lat = []
    for k in range(0, 200):
        Q = F(k, 12)  # Q_F / s on a fine grid
        whole = is_int(F(4, 3) * Q)
        lat.append((Q, whole))
    passing = [q for q, ok in lat if ok]
    expected = [F(3 * m, 4) for m in range(0, 200) if F(3 * m, 4) < F(200, 12)]
    out["time_repeat_lattice"] = {"route": "exact scan of Q_F/s in steps of 1/12",
                                  "value_first": [str(q) for q in passing[:5]],
                                  "target": "Q_F = 3 m s_F / 4", "pass": passing == expected}
    own, shared = [], []
    for m in range(0, 81):
        Q = F(3 * m, 4)
        own.append((is_int(F(2, 3) * Q) and is_int(F(1, 3) * Q)) == (m % 4 == 0))
        shared.append((is_int(F(2, 3) * Q) and is_int(2 * F(1, 3) * Q)) == (m % 2 == 0))
    out["mode_lattices"] = {"route": "exact, m = 0..80 on the time-repeat lattice",
                            "value": {"own_period_every_fourth": all(own),
                                      "shared_period_every_second": all(shared)},
                            "target": "every 4th step on own periods, every 2nd on the shared period",
                            "pass": all(own) and all(shared)}
    Q = F(3, 4)
    orbit = (F(2, 3) * Q, F(1, 3) * Q)
    contrib = (1 * orbit[0], 2 * orbit[1])
    out["first_step"] = {"route": "exact", "value": {"orbit_actions": [str(x) for x in orbit],
                                                    "time_repeat_contributions": [str(x) for x in contrib],
                                                    "total": str(sum(contrib))},
                         "target": {"orbit_actions": ["1/2", "1/4"], "contributions": ["1/2", "1/2"], "total": "1"},
                         "pass": orbit == (F(1, 2), F(1, 4)) and contrib == (F(1, 2), F(1, 2)) and sum(contrib) == 1}

    # (d) converse class: modes pass one by one but the whole fails. Exhaustive, sixths, four modes.
    grid = [F(i, 6) for i in range(0, 13)]
    S = (1, 2, 3, 4)
    whole_only = converse = 0
    for J in itertools.product(grid, repeat=4):
        whole = is_int(sum(n * j for n, j in zip(S, J)))
        modes_ok = all(is_int(j) for j in J)
        whole_only += whole and not modes_ok
        converse += modes_ok and not whole
    # random rationals with larger denominators and random index sets
    conv_rand = 0
    for _ in range(20000):
        idx = random.sample(range(1, 12), random.randint(1, 5))
        J = [F(random.randint(-30, 30), random.choice((1, 1, 2, 3, 5, 7))) for _ in idx]
        if all(is_int(j) for j in J) and not is_int(sum(n * j for n, j in zip(idx, J))):
            conv_rand += 1
    out["converse_class"] = {"route": "exhaustive 13^4 grid in sixths on modes 1..4, plus 20000 random rationals",
                             "value": {"whole_only": whole_only, "converse_grid": converse,
                                       "converse_random": conv_rand},
                             "target": "converse 0, whole-only nonzero",
                             "pass": converse == 0 and conv_rand == 0 and whole_only > 0}
    return out


# ---------------------------------------------------------------- QS-03 electric thirds, own route
def recompute_electric():
    def circ(n, J, phi, tau):
        r = math.sqrt(abs(J) / n)
        sg = 1.0 if J >= 0 else -1.0
        th = n * tau + phi
        X = (r * math.cos(th), sg * r * math.sin(th))
        V = (-r * n * math.sin(th), sg * r * n * math.cos(th))
        return X[0] * V[1] - X[1] * V[0]
    worst = 0.0
    for tau in [random.uniform(-20, 20) for _ in range(200)] + [0.0, math.pi, 2.5]:
        J1 = circ(1, 2 / 3, 0.0, tau)
        J2 = circ(2, 2 / 3, math.pi / 2, tau)
        J3 = circ(3, -1 / 3, math.pi, tau)
        worst = max(worst, abs(J1 - 2 / 3), abs(J2 - 2 / 3), abs(J3 + 1 / 3), abs(J1 + J2 + J3 - 1))
    total_return = cmath.exp(2j * math.pi * 1.0)
    each = [cmath.exp(2j * math.pi * x) for x in (2 / 3, 2 / 3, -1 / 3)]
    return {"route": "eps(X, V) of QS-03's circles at 203 clock readings; returns by cmath",
            "value": {"max_error": worst, "total_return": [round(total_return.real, 12), round(total_return.imag, 12)],
                      "each_return_distance_from_1": [round(abs(z - 1), 12) for z in each]},
            "target": "2/3, 2/3, -1/3, total 1; whole return 1; each third's return not 1",
            "pass": worst < 1e-12 and abs(total_return - 1) < 1e-12 and all(abs(z - 1) > 0.5 for z in each)}


# ---------------------------------------------------------------- colour sign and seven returns
def recompute_colour():
    out = {}
    ok = True
    for b in range(-80, 81):
        m = F(b, 8)
        neg = abs(cmath.exp(2j * math.pi * float(m)) + 1) < 1e-12
        half = (m - F(1, 2)).denominator == 1
        ok = ok and (neg == half)
    for _ in range(5000):
        x = random.uniform(-10, 10)
        neg = abs(cmath.exp(2j * math.pi * x) + 1) < 1e-12
        ok = ok and (not neg)  # a random real is never exactly a half-integer here
    out["colour_sign"] = {"route": "cmath on m = b/8, b = -80..80, and 5000 random reals",
                          "value": ok, "target": "e^{2 pi i m} = -1 exactly at m in Z + 1/2", "pass": ok}
    # electric half unit with colour line and five unit returns
    cases = []
    for b in range(-16, 17):
        m = F(b, 4)
        u = [cmath.exp(1j * math.pi), cmath.exp(2j * math.pi * float(m))] + [1] * 5
        prod = 1
        for z in u:
            prod *= z
        joint = abs(prod - 1) < 1e-12
        space = all(abs(z - 1) < 1e-12 for z in u)
        cases.append((m, joint, space))
    good = all((joint and not space) == ((m - F(1, 2)).denominator == 1) for m, joint, space in cases)
    out["electric_colour"] = {"route": "cmath product of (e^{i pi}, e^{2 pi i m}, 1,1,1,1,1), m = b/4",
                              "value": good,
                              "target": "joint passes and D-SPACE fails exactly at half-integer m; at m=1/2 product +1",
                              "pass": good}
    # classification on a grid of sixths: complex product route and exact route
    joint_only_c = space_only_c = joint_only_x = 0
    roots = [cmath.exp(2j * math.pi * k / 6) for k in range(6)]
    for t in itertools.product(range(6), repeat=7):
        prod = 1
        for k in t:
            prod *= roots[k]
        jc = abs(prod - 1) < 1e-9
        sc = all(k == 0 for k in t)
        joint_only_c += jc and not sc
        space_only_c += sc and not jc
        jx = sum(t) % 6 == 0
        joint_only_x += jx and not sc
    out["seven_space_sixths"] = {"route": "6^7 = 279936 profiles; complex product with tolerance and exact residue sum",
                                 "value": {"joint_only_complex": joint_only_c, "joint_only_exact": joint_only_x,
                                           "space_only": space_only_c},
                                 "target": {"joint_only": 6 ** 6 - 1, "space_only": 0},
                                 "pass": joint_only_c == joint_only_x == 6 ** 6 - 1 and space_only_c == 0}
    # an irregular grid that is not a group: {0, 1/3, 1/2, 2/3}
    vals = [F(0), F(1, 3), F(1, 2), F(2, 3)]
    jo = so = 0
    for t in itertools.product(vals, repeat=7):
        prod = 1
        for x in t:
            prod *= cmath.exp(2j * math.pi * float(x))
        jc = abs(prod - 1) < 1e-9
        sc = all(x == 0 for x in t)
        jx = is_int(sum(t))
        assert jc == jx
        jo += jc and not sc
        so += sc and not jc
    out["seven_space_irregular"] = {"route": "4^7 profiles on {0,1/3,1/2,2/3}; complex product equals exact sum test",
                                    "value": {"joint_only": jo, "space_only": so},
                                    "target": "space_only 0; joint_only = (integer-sum profiles) - 1", "pass": so == 0}
    # Codex's colour_eighths assertion is an identity for every rational m
    vac = all(is_int(F(1, 2) + F(b, 97)) == is_int(F(b, 97) - F(1, 2)) for b in range(-500, 501))
    out["codex_colour_eighths_is_identity"] = {"route": "the same assertion on m = b/97", "value": vac,
                                               "target": "true for every m (checks nothing about the sign)",
                                               "pass": vac}
    return out


# ---------------------------------------------------------------- placements, CE split, readout
def compositions(total, k):
    if k == 0:
        if total == 0:
            yield ()
        return
    if k == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, k - 1):
            yield (first,) + rest


def recompute_placements():
    D = 6
    counts = []
    for k in range(0, 8):
        n_pass = 0
        for c in compositions(D, k):
            p = [F(x, D) for x in c]
            if all(is_int(x) for x in p if x != 0):
                assert sorted(p) == [F(0)] * (k - 1) + [F(1)]
                n_pass += 1
        counts.append(n_pass)
    return {"route": "all one-unit share vectors on a grid of sixths, k = 0..7; occupied parts tested whole",
            "value": counts, "target": list(range(8)), "pass": counts == list(range(8))}


def recompute_ce():
    def joint_action(p):
        k = len(p)
        b = [[math.sqrt(p[l]) if i == l else 0.0 for i in range(k)] for l in range(k)]
        phi = [[1.0 if r == l else 0.0 for r in range(k)] for l in range(k)]
        psi = [[sum(b[l][i] * phi[l][r] for l in range(k)) for r in range(k)] for i in range(k)]
        return sum(abs(x) ** 2 for row in psi for x in row), b
    ja, b = joint_action([0.75, 0.25])
    M = [[sum(b[l][i] * b[l][j] for l in range(2)) for j in range(2)] for i in range(2)]
    det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    trace = M[0][0] + M[1][1]
    all_splits = all(abs(joint_action([t / 100, 1 - t / 100])[0] - 1) < 1e-12 for t in range(101))
    three = all(abs(joint_action(list(map(lambda x: x / 12, c)))[0] - 1) < 1e-12 for c in compositions(12, 3))
    parts_whole = [is_int(F(3, 4)), is_int(F(1, 4))]
    return {"route": "explicit 2x2 joint wave with partsOf and stdTags; occupation matrix trace and determinant",
            "value": {"joint_action": ja, "every_split_t_over_100": all_splits, "every_3_split_twelfths": three,
                      "parts_whole": parts_whole, "occ_trace": trace, "occ_det": det},
            "target": "joint action 1 at every split; CE parts not whole (WHOLES-ARE-PARTS, ORTH-TRIPS fail); "
                      "FIBRE-DATA would need one rank-one term of action 1 (trace 1), but det = 3/16 != 0 (rank 2)",
            "pass": abs(ja - 1) < 1e-12 and all_splits and three and parts_whole == [False, False]
                    and abs(trace - 1) < 1e-12 and abs(det - 3 / 16) < 1e-12}


def recompute_readout():
    D = 12
    ok = True
    n = 0
    for k in range(1, 6):
        for c in compositions(D, k):
            q = [F(x, D) for x in c]
            one_click = sum(1 for x in q if x == 1) == 1
            one_place = sum(1 for x in q if x != 0) == 1
            lattice = all(is_int(x) for x in q)
            ok = ok and (one_click == one_place == lattice)
            n += 1
    return {"route": "all one-unit terminal vectors on a grid of twelfths, k = 1..5", "value": {"vectors": n, "equivalent": ok},
            "target": "exactly one bin at s <=> one-place vector <=> every q_i on the lattice", "pass": ok}


if __name__ == "__main__":
    res = {"flavour": recompute_flavour(), "electric": recompute_electric(), "colour": recompute_colour(),
           "placements": recompute_placements(), "ce_split": recompute_ce(), "readout": recompute_readout()}
    flat = []

    def walk(x):
        if isinstance(x, dict):
            if "pass" in x:
                flat.append(x["pass"])
            for v in x.values():
                walk(v)
    walk(res)
    res["all_pass"] = all(flat)
    res["checks"] = len(flat)
    print(json.dumps(res, indent=1, default=str))
