#!/usr/bin/env python3
"""Independent recomputation for the QS-05 review (the up quark's flavour wave).

Routes are chosen to differ from the unit's numeric_check.py:
  - exact rational arithmetic (fractions) for the modal formulas, the overlaps by product-to-sum,
    the counts, the timing set by exact interval intersection, the half-action test;
  - Gauss-Legendre quadrature (nodes by Newton iteration) with complex-step derivatives of the wave
    (the unit used Simpson with real finite differences);
  - the Duhamel integral (I-fl G4) and a velocity-Verlet integrator for the port (the unit used RK4);
  - shooting with bisection for the fixed-end spectrum.
Standard library only. Run: python -I -B recompute.py  (writes recompute_out.json beside it).
"""
import cmath
import itertools
import json
import math
import os
import random
from fractions import Fraction as Fr

PI = math.pi
OUT = []


def rec(name, route, value, target, ok, note=""):
    OUT.append({"name": name, "route": route, "value": str(value), "target": str(target), "pass": bool(ok), "note": note})


# ---------------------------------------------------------------- Gauss-Legendre nodes
def legendre_nodes(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(PI * (i - 0.25) / (n + 0.5))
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


GX, GW = legendre_nodes(64)


def gl(f, a, b, panels=8):
    s = 0.0
    h = (b - a) / panels
    for p in range(panels):
        lo = a + p * h
        for x, w in zip(GX, GW):
            s += w * f(lo + (x + 1) * h / 2) * h / 2
    return s


# ---------------------------------------------------------------- the wave
def profile(L, n, xi):
    return math.sqrt(2) * math.sin(n * PI * xi / L)


def wave_c(modes, v, L, tau, xi):
    """complex-capable wave value; modes: {n: (A, delta)}"""
    s = 0
    for n, (A, d) in modes.items():
        w = n * PI * v / L
        s += A * cmath.cos(w * tau + d) * math.sqrt(2) * cmath.sin(n * PI * xi / L)
    return s


H = 1e-30


def u_tau(modes, v, L, tau, xi):
    return (wave_c(modes, v, L, tau + 1j * H, xi)).imag / H


def u_xi(modes, v, L, tau, xi):
    return (wave_c(modes, v, L, tau, xi + 1j * H)).imag / H


def energy_quad(modes, I, v, L, tau):
    f = lambda xi: u_tau(modes, v, L, tau, xi) ** 2 + v * v * u_xi(modes, v, L, tau, xi) ** 2
    return I / 2 * (1 / L) * gl(f, 0.0, L)


# 1. Both occupied modes of the worked preparation, exact
for (I, w1, Q) in [(Fr(1), Fr(1), Fr(1)), (Fr(7, 3), Fr(5, 2), Fr(11, 4)), (Fr(3, 7), Fr(2, 9), Fr(13, 5))]:
    c1, c2 = Fr(2, 3) * Q, Fr(1, 3) * Q
    w2 = 2 * w1
    A1sq, A2sq = 2 * c1 / (I * w1), 2 * c2 / (I * w2)
    E1, E2 = I * w1 ** 2 * A1sq / 2, I * w2 ** 2 * A2sq / 2
    J1, J2 = I * w1 * A1sq / 2, I * w2 * A2sq / 2
    tag = "I=%s w1=%s QF=%s" % (I, w1, Q)
    rec("J_1 = 2QF/3, J_2 = QF/3 (%s)" % tag, "exact", (J1, J2), (c1, c2), J1 == c1 and J2 == c2)
    rec("E_1 = E_2 = 2 w1 QF/3 (%s)" % tag, "exact", (E1, E2), Fr(2, 3) * w1 * Q, E1 == E2 == Fr(2, 3) * w1 * Q)
    rec("E_F = 4 w1 QF/3 (%s)" % tag, "exact", E1 + E2, Fr(4, 3) * w1 * Q, E1 + E2 == Fr(4, 3) * w1 * Q)
    rec("E_F - w1 QF = w1 QF/3 (least energy at the same action) (%s)" % tag, "exact", E1 + E2 - w1 * (J1 + J2),
        w1 * Q / 3, E1 + E2 - w1 * (J1 + J2) == w1 * Q / 3)
    rec("candidate cycles sum J = QF, sum nJ = 4QF/3 = E_F/w1 (%s)" % tag, "exact", (J1 + J2, J1 + 2 * J2),
        (Q, Fr(4, 3) * Q), J1 + J2 == Q and J1 + 2 * J2 == Fr(4, 3) * Q == (E1 + E2) / w1)

# 2. The flavour energy of the wave by Gauss-Legendre quadrature with complex-step derivatives
random.seed(5)
for (I, v, L, Q) in [(1.0, 1.0, PI, 1.0), (1.7, 0.9, 2.3, 1.1), (0.4, 2.6, 0.7, 3.2)]:
    w1 = PI * v / L
    A1 = math.sqrt(2 * (2 / 3 * Q) / (I * w1))
    A2 = math.sqrt(2 * (1 / 3 * Q) / (I * 2 * w1))
    for tau in [0.0, 0.37, 2.9, 11.3]:
        d1, d2 = random.uniform(-3, 3), random.uniform(-3, 3)
        modes = {1: (A1, d1), 2: (A2, d2)}
        E = energy_quad(modes, I, v, L, tau)
        tgt = 4 / 3 * w1 * Q
        rec("E_F by GL quadrature, I=%g v=%g L=%g QF=%g tau=%g" % (I, v, L, Q, tau), "GL64x8+complex-step", E, tgt,
            abs(E - tgt) < 1e-11 * max(1, tgt))
        # transform: projections on phi_1..phi_5
        for j in range(1, 6):
            qj = (1 / L) * gl(lambda xi: profile(L, j, xi) * wave_c(modes, v, L, tau, xi).real, 0.0, L)
            if j in modes:
                A, d = modes[j]
                t = A * math.cos(j * w1 * tau + d)
            else:
                t = 0.0
            rec("transform q_%d (L=%g tau=%g)" % (j, L, tau), "GL64x8", qj, t, abs(qj - t) < 1e-12)
        # fixed ends and return at T_F
        e0 = wave_c(modes, v, L, tau, 0.0).real
        eL = wave_c(modes, v, L, tau, L).real
        xi0 = 0.3 * L
        ret = wave_c(modes, v, L, tau + 2 * PI / w1, xi0).real - wave_c(modes, v, L, tau, xi0).real
        rec("fixed ends and return at T_F (L=%g tau=%g)" % (L, tau), "direct", (e0, eL, ret), (0, 0, 0),
            abs(e0) < 1e-12 and abs(eL) < 1e-12 and abs(ret) < 1e-10)
        # free equation u_tt = v^2 u_xixi by complex step on the analytic first derivative + central difference
        hh = 1e-5
        utt = (u_tau(modes, v, L, tau + hh, xi0) - u_tau(modes, v, L, tau - hh, xi0)) / (2 * hh)
        uxx = (u_xi(modes, v, L, tau, xi0 + hh) - u_xi(modes, v, L, tau, xi0 - hh)) / (2 * hh)
        rec("free equation u_tt = v^2 u_xixi (L=%g tau=%g)" % (L, tau), "complex-step+central", utt, v * v * uxx,
            abs(utt - v * v * uxx) < 1e-6 * max(1, abs(utt)))

# 3. Transition energy and its sign, exact, every pair up to 12
ok = True
for nu in range(1, 13):
    for nd in range(1, 13):
        dE = Fr(nu - nd, 3)  # in units w1 QF
        ok &= ((dE < 0) == (nu < nd))
rec("d->u flavour energy change (nu-nd) w1 QF/3 < 0 iff nu < nd, all pairs 1..12", "exact", ok, True, ok)
dE12 = 1 * Fr(1, 3) - 2 * Fr(1, 3)
rec("d->u on (1,2): Delta E_F = -w1 QF/3 (release)", "exact", dE12, Fr(-1, 3), dE12 == Fr(-1, 3))
dE21 = 2 * Fr(1, 3) - 1 * Fr(1, 3)
rec("swapped (2,1): the same change costs +w1 QF/3", "exact", dE21, Fr(1, 3), dE21 == Fr(1, 3))
eq_ok = all(((Fr(nu) * Fr(2, 3) == Fr(nd) * Fr(1, 3)) == (nd == 2 * nu)) for nu in range(1, 40) for nd in range(1, 80))
rec("equal modal energies iff nd = 2 nu (1..39 x 1..79)", "exact", eq_ok, True, eq_ok)


# 4. Overlaps: exact product-to-sum route and GL numeric
def what(j):
    # (1/pi) int_0^pi cos x cos(j x) dx  for j >= 0
    return Fr(1, 2) if j == 1 else Fr(0)


def C_exact(m, n):
    return what(abs(m - n)) - what(m + n)


ok_all = True
for L in [1.0, 2.3, PI]:
    for m in range(1, 9):
        for n in range(1, 9):
            ex = C_exact(m, n)
            frm = Fr((1 if m == n + 1 else 0) + (1 if m + 1 == n else 0), 2)
            num = (1 / L) * gl(lambda xi: profile(L, m, xi) * math.cos(PI * xi / L) * profile(L, n, xi), 0.0, L)
            good = ex == frm and abs(num - float(frm)) < 1e-12
            ok_all &= good
rec("F_mn = (delta_{m,n+1}+delta_{m,n-1})/2, m,n in 1..8, three L (exact product-to-sum and GL)", "exact+GL", ok_all,
    True, ok_all)
rec("F_12 = F_21 = 1/2", "exact", (C_exact(1, 2), C_exact(2, 1)), "1/2", C_exact(1, 2) == C_exact(2, 1) == Fr(1, 2))
trans = all(C_exact(1 + s, 2 + s) == Fr(1, 2) and C_exact(2 + s, 1 + s) == Fr(1, 2) for s in range(0, 200))
rec("translations (1+s, 2+s): F = 1/2, s = 0..199", "exact", trans, True, trans)
dil = all(C_exact(k, 2 * k) == 0 and C_exact(2 * k, k) == 0 for k in range(2, 200))
rec("dilations (k, 2k), k = 2..199: F = 0", "exact", dil, True, dil)
const_ok = all(((1 / 2.3) * gl(lambda xi: profile(2.3, m, xi) * profile(2.3, n, xi), 0, 2.3) - (1.0 if m == n else 0.0)) < 1e-12
               for m in range(1, 7) for n in range(1, 7))
rec("constant profile C_mn = delta_mn (GL)", "GL", const_ok, True, const_ok)
# the drive on a pure first-mode displacement: projections and the initial acceleration q2''(0) = -eps q1/2
L, v, I = 2.3, 0.9, 1.7
q1, eps = 0.83, 0.21
proj = [(1 / L) * gl(lambda xi: profile(L, n, xi) * math.cos(PI * xi / L) * q1 * profile(L, 1, xi), 0, L) for n in range(1, 6)]
rec("w q1 phi_1 projects to (0, q1/2, 0, 0, 0)", "GL", [round(p, 14) for p in proj], [0, q1 / 2, 0, 0, 0],
    abs(proj[0]) < 1e-12 and abs(proj[1] - q1 / 2) < 1e-12 and all(abs(p) < 1e-12 for p in proj[2:]))
# integrate the coupled modal equations of I-fl G3, q_n'' + w_n^2 q_n = -eps sum_m C_nm q_m, modes 1..6, Verlet
Nm = 6
w = [(n + 1) * PI * v / L for n in range(Nm)]
Cm = [[float(C_exact(a + 1, b + 1)) for b in range(Nm)] for a in range(Nm)]


def acc(q):
    return [-w[a] ** 2 * q[a] - eps * sum(Cm[a][b] * q[b] for b in range(Nm)) for a in range(Nm)]


q = [q1] + [0.0] * (Nm - 1)
a0 = acc(q)
rec("I-fl G3: q2''(0) = -eps q1/2 from the modal equations", "direct", a0[1], -eps * q1 / 2, abs(a0[1] + eps * q1 / 2) < 1e-15)
rec("I-fl G3: q3''(0) = 0 (no direct 1 -> 3 drive)", "direct", a0[2], 0.0, abs(a0[2]) < 1e-15)
# short Verlet run: q2(t) ~ -eps q1 t^2/4 at small t
dt, steps = 1e-5, 200
qq, vv = q[:], [0.0] * Nm
aa = acc(qq)
for _ in range(steps):
    vh = [vv[i] + 0.5 * dt * aa[i] for i in range(Nm)]
    qq = [qq[i] + dt * vh[i] for i in range(Nm)]
    aa = acc(qq)
    vv = [vh[i] + 0.5 * dt * aa[i] for i in range(Nm)]
t = dt * steps
rec("Verlet: q2(t)/(t^2/2) -> q2''(0) = -eps q1/2 at t = 2e-3", "verlet", qq[1] / (t * t / 2), -eps * q1 / 2,
    abs(qq[1] / (t * t / 2) + eps * q1 / 2) < 1e-4)


# 5. The driven port: Duhamel integral (I-fl G4) and velocity-Verlet; work by GL; worked example
def port_force(I, om, h, T, t):
    return -2 * I * om * h * math.sin(om * t) / T


for (I, a, h, j) in [(1.0, math.sqrt(2), -math.sqrt(2), 1), (1.0, 0.0, 1.0, 2), (1.7, 0.4, -0.9, 3), (0.6, -1.2, 0.5, 5)]:
    om, T = float(j), 2 * PI
    # Duhamel: q(T) = a cos(om T) + int_0^T sin(om (T - s)) F(s) / (I om) ds; r(T) = -a om sin(om T) + int cos(om(T-s)) F/I ds
    qT = a * math.cos(om * T) + gl(lambda s: math.sin(om * (T - s)) * port_force(I, om, h, T, s) / (I * om), 0, T, 16)
    rT = -a * om * math.sin(om * T) + gl(lambda s: math.cos(om * (T - s)) * port_force(I, om, h, T, s) / I, 0, T, 16)
    rec("port Duhamel endpoint q(T) = a + h (I=%g a=%g h=%g j=%d)" % (I, a, h, j), "Duhamel+GL", qT, a + h, abs(qT - a - h) < 1e-12)
    rec("port Duhamel endpoint r(T) = 0 (I=%g a=%g h=%g j=%d)" % (I, a, h, j), "Duhamel+GL", rT, 0.0, abs(rT) < 1e-12)
    # Verlet integration of x'' = f/I - om^2 x, work = sum f * xdot dt (trapezoid on Verlet velocities)
    N = 200000
    dt = T / N
    x, xd = a, 0.0
    W = 0.0
    f0 = port_force(I, om, h, T, 0.0)
    acc0 = f0 / I - om * om * x
    for k in range(N):
        tk = k * dt
        p_before = port_force(I, om, h, T, tk) * xd
        vh = xd + 0.5 * dt * acc0
        x = x + dt * vh
        f1 = port_force(I, om, h, T, tk + dt)
        acc0 = f1 / I - om * om * x
        xd = vh + 0.5 * dt * acc0
        W += 0.5 * dt * (p_before + f1 * xd)
    Wt = I * om * om * (a * h + h * h / 2)
    rec("port Verlet endpoint x(T) = a + h, v(T) = 0 (I=%g a=%g h=%g j=%d)" % (I, a, h, j), "verlet", (x, xd), (a + h, 0.0),
        abs(x - a - h) < 1e-6 and abs(xd) < 1e-6)
    rec("port Verlet work = I w^2 (a h + h^2/2) (I=%g a=%g h=%g j=%d)" % (I, a, h, j), "verlet", W, Wt, abs(W - Wt) < 1e-6)
    dEn = I * om * om * ((a + h) ** 2 - a ** 2) / 2
    rec("port work = change of the mode energy (I=%g a=%g h=%g j=%d)" % (I, a, h, j), "exact-float", Wt, dEn, abs(Wt - dEn) < 1e-12)
# worked example exact in sqrt-free form: W1 = 1*1*(a h + h^2/2) with a h = -2, h^2 = 2; W2 = 4*(0 + 1/2)
W1 = Fr(-2) + Fr(2, 2)
W2 = 4 * (0 + Fr(1, 2))
rec("worked port: W_1 = -1, W_2 = +2, net 1", "exact", (W1, W2, W1 + W2), (-1, 2, 1), W1 == -1 and W2 == 2 and W1 + W2 == 1)
E_before = Fr(1) * 1 * 2 / 2 + 0
E_after = 0 + Fr(1) * 4 * 1 / 2
J_before, J_after = E_before / 1, E_after / 2
rec("worked port: energies (1,0) -> (0,2), matched action 1 -> 1", "exact", (E_before, E_after, J_before, J_after), (1, 2, 1, 1),
    E_before == 1 and E_after == 2 and J_before == 1 and J_after == 1)
# extra route: the d -> u blend change done by two ports (I = w1 = QF = 1): neutron (1/3, 2/3) -> proton (2/3, 1/3)
a1, a1s = math.sqrt(2 * (1 / 3)), math.sqrt(2 * (2 / 3))
a2, a2s = math.sqrt(2 * (2 / 3) / 2), math.sqrt(2 * (1 / 3) / 2)
Wb1 = 1 * 1 * (a1 * (a1s - a1) + (a1s - a1) ** 2 / 2)
Wb2 = 1 * 4 * (a2 * (a2s - a2) + (a2s - a2) ** 2 / 2)
rec("extra: d->u by ports, W_1 + W_2 = -w1 QF/3 (the release, returned to the source)", "exact-float", (Wb1, Wb2, Wb1 + Wb2),
    (1 / 3, -2 / 3, -1 / 3), abs(Wb1 - 1 / 3) < 1e-14 and abs(Wb2 + 2 / 3) < 1e-14 and abs(Wb1 + Wb2 + 1 / 3) < 1e-14)

# 6. Counts by enumeration
perms = list(itertools.permutations(range(6)))
rec("6! bijections of six names onto six indices", "enumerate", len(perms), 720, len(perms) == 720)
idx = [1, 2, 3, 4, 5, 6]
assign = set(tuple(idx[p[i]] for i in range(6)) for p in perms)
rec("720 distinct assignments, each with the same index set", "enumerate", (len(assign), all(set(a) == set(idx) for a in assign)), (720, True),
    len(assign) == 720 and all(set(a) == set(idx) for a in assign))
within = [p for p in perms if all((p[i] < 3) == (i < 3) for i in range(6))]
rec("within independent electric signs (3+3): 3!3! = 36", "enumerate", len(within), 36, len(within) == 36)

# 7. The exact timing set by exact interval intersection on [lo, 6]
windows = [(Fr(5284, 1000), Fr(5302, 1000)), (Fr(881, 100), Fr(1113, 100)), (Fr(5049, 10), Fr(5087, 10)), (Fr(17760), Fr(17772))]
LO, HI = Fr(1, 10), Fr(6)


def union_on(win, lo, hi):
    l, u = win
    dmin = max(1, math.floor(l / hi))
    dmax = math.ceil(u / lo)
    iv = []
    for d in range(dmin, dmax + 1):
        a, b = l / d, u / d
        if b < lo or a > hi:
            continue
        iv.append((max(a, lo), min(b, hi)))
    iv.sort()
    merged = []
    for a, b in iv:
        if merged and a <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], b))
        else:
            merged.append((a, b))
    return merged


def intersect(A, B):
    i = j = 0
    out = []
    while i < len(A) and j < len(B):
        a = max(A[i][0], B[j][0])
        b = min(A[i][1], B[j][1])
        if a <= b:
            out.append((a, b))
        if A[i][1] < B[j][1]:
            i += 1
        else:
            j += 1
    return out


S = union_on(windows[0], LO, HI)
for wdw in windows[1:]:
    S = intersect(S, union_on(wdw, LO, HI))
closed = [(Fr(5284, 1000), Fr(5087, 960))] + [(Fr(5284, 1000) / k, Fr(5302, 1000) / k) for k in range(2, 60)
                                               if Fr(5302, 1000) / k >= LO]
closed = sorted((max(a, LO), min(b, HI)) for a, b in closed)
rec("exact surviving set on [0.1, 6] by interval intersection equals the closed form", "exact-intervals", len(S), len(closed),
    S == closed, "components: %d" % len(S))
rec("its maximum is 5087/960 = 508.7/96", "exact-intervals", max(b for _, b in S), Fr(5087, 960), max(b for _, b in S) == Fr(5087, 960))
wg = [1, 2, 96, 3358]
shared = (max(windows[i][0] / wg[i] for i in range(4)), min(windows[i][1] / wg[i] for i in range(4)))
rec("witness gaps (1, 2, 96, 3358): shared interval [5.2888624, 5.2924360]", "exact", (float(shared[0]), float(shared[1])),
    (5.2888624, 5.2924360), abs(float(shared[0]) - 5.2888624) < 5e-8 and abs(float(shared[1]) - 5.2924360) < 5e-8)
rec("witness at 5.290 lies in every window", "exact", [float(wg[i] * Fr(529, 100)) for i in range(4)], "windows",
    all(windows[i][0] <= wg[i] * Fr(529, 100) <= windows[i][1] for i in range(4)))

# 8. Alias moves
ok = True
for _ in range(500):
    Om = Fr(random.randint(1, 10 ** 6), random.randint(1, 10 ** 4))
    d, k = random.randint(1, 5000), random.randint(1, 50)
    m, n, s = random.randint(1, 1000), random.randint(1, 1000), random.randint(0, 1000)
    ok &= (d * k) * (Om / k) == d * Om and ((n + s) - (m + s)) == n - m
rec("dilation (Omega/k, k d) keeps the rate; translation keeps the gap (500 exact samples)", "exact", ok, True, ok)

# 9. The half-action test of I-fl N1
for (I, w, s) in [(1.0, 1.0, 1.0), (2.3, 0.7, 0.31), (0.2, 5.0, 7.0)]:
    A = math.sqrt(s / (I * w))
    J = I * w * A * A / 2
    ph = cmath.exp(2j * PI * J / s)
    rec("half-action mode J_1 = s/2, phase = -1 (I=%g w=%g s=%g)" % (I, w, s), "direct", (J, ph), (s / 2, -1),
        abs(J - s / 2) < 1e-14 and abs(ph + 1) < 1e-14)
# amplitude scaling and no least positive action
rec("A -> A/sqrt2 halves J (no least positive action)", "exact-float", 1.3 * 0.7 * (0.9 / math.sqrt(2)) ** 2 / 2,
    1.3 * 0.7 * 0.9 ** 2 / 4, abs(1.3 * 0.7 * (0.9 / math.sqrt(2)) ** 2 / 2 - 1.3 * 0.7 * 0.9 ** 2 / 4) < 1e-15)

# 10. Least energy: exhaustive over small rational action lists
ok = True
grid = [Fr(0), Fr(1, 3), Fr(1, 2), Fr(1)]
for J in itertools.product(grid, repeat=4):
    lhs = sum(J)
    rhs = sum((i + 1) * J[i] for i in range(4))
    ok &= lhs <= rhs and ((lhs == rhs) == all(J[i] == 0 for i in range(1, 4)))
rec("w1 sum J <= sum n w1 J, equality iff only index 1 occupied (exhaustive 4^4)", "exact", ok, True, ok)

# 11. The port readout: onset power F0 r_j; quarter-cycle reading; deviation under continuous forcing
L, v, I = 2.3, 0.9, 1.7
w1 = PI * v / L
modes = {1: (0.8, 0.4), 2: (0.5, -1.1), 4: (0.3, 2.0)}
F0, j, tau = 0.37, 2, 0.9
P = (1 / L) * gl(lambda xi: F0 * profile(L, j, xi) * u_tau(modes, v, L, tau, xi), 0, L)
A, d = modes[j]
rj = -A * j * w1 * math.sin(j * w1 * tau + d)
rec("onset power <F0 phi_j, u_dot> = F0 r_j", "GL+complex-step", P, F0 * rj, abs(P - F0 * rj) < 1e-12)
rq = -A * j * w1 * math.sin(j * w1 * (PI / (2 * j * w1)) + d)
rec("quarter-cycle reading r_j = -w_j q_j(0)", "direct", rq, -j * w1 * A * math.cos(d), abs(rq + j * w1 * A * math.cos(d)) < 1e-14)
# a port held on after onset: the mode is driven, and its power differs from F0 r_j^free by (F0^2/(I w)) sin(w t)
wj = j * w1
t_on = 0.6
r_forced = -A * wj * math.sin(wj * t_on + d) + (F0 / (I * wj)) * math.sin(wj * t_on)
dev = F0 * r_forced - F0 * (-A * wj * math.sin(wj * t_on + d))
rec("port held on for t = 0.6: power differs from the free-wave value by F0^2 sin(w t)/(I w)", "direct", dev,
    F0 * F0 * math.sin(wj * t_on) / (I * wj), abs(dev - F0 * F0 * math.sin(wj * t_on) / (I * wj)) < 1e-15,
    "the free-wave formula of Leaf.independent_tag holds at onset on a fresh copy, not for a port held on")

# 12. Clock registration, exact
ok = True
for f in [Fr(1, 2), Fr(3), Fr(7, 5)]:
    for (I, om, A) in [(Fr(1), Fr(1), Fr(1)), (Fr(5, 3), Fr(2, 7), Fr(9, 4))]:
        J0, E0 = I * om * A * A / 2, I * om * om * A * A / 2
        Jf, Ef = (I / f) * (f * om) * A * A / 2, (I / f) * (f * om) ** 2 * A * A / 2
        ok &= Jf == J0 and Ef == f * E0
rec("clock registration: action unchanged, energy times f (exact)", "exact", ok, True, ok)

# 13. Reference flavour energies on (1, 2), units w1 QF
ref = {"p": (Fr(2, 3), Fr(1, 3)), "n": (Fr(1, 3), Fr(2, 3)), "pi+": (Fr(1, 2), Fr(1, 2)), "Delta++": (Fr(1), Fr(0)), "pbar": (Fr(2, 3), Fr(1, 3))}
tgt = {"p": Fr(4, 3), "n": Fr(5, 3), "pi+": Fr(3, 2), "Delta++": Fr(1), "pbar": Fr(4, 3)}
for k, (cu, cd) in ref.items():
    e = cu + 2 * cd
    rec("reference flavour energy %s" % k, "exact", e, tgt[k], e == tgt[k])

# 14. Fixed-end spectrum by shooting: X'' = -lam X, X(0) = 0, X'(0) = 1; roots of X(L; lam)
def shoot(lam, L, N=4000):
    hstep = L / N
    x, y = 0.0, 1.0
    for _ in range(N):
        k1x, k1y = y, -lam * x
        k2x, k2y = y + hstep / 2 * k1y, -lam * (x + hstep / 2 * k1x)
        k3x, k3y = y + hstep / 2 * k2y, -lam * (x + hstep / 2 * k2x)
        k4x, k4y = y + hstep * k3y, -lam * (x + hstep * k3x)
        x += hstep / 6 * (k1x + 2 * k2x + 2 * k3x + k4x)
        y += hstep / 6 * (k1y + 2 * k2y + 2 * k3y + k4y)
    return x


L = 2.3
roots = []
grid_l = [-5.0 + 0.05 * i for i in range(0, 1200)]
vals = [shoot(l, L, 800) for l in grid_l]
for i in range(len(grid_l) - 1):
    if vals[i] == 0 or vals[i] * vals[i + 1] < 0:
        lo, hi = grid_l[i], grid_l[i + 1]
        flo = shoot(lo, L)
        for _ in range(60):
            mid = (lo + hi) / 2
            fm = shoot(mid, L)
            if flo * fm <= 0:
                hi = mid
            else:
                lo, flo = mid, fm
        roots.append((lo + hi) / 2)
expect = [(n * PI / L) ** 2 for n in range(1, 20) if (n * PI / L) ** 2 < grid_l[-1]]
rec("fixed-end spectrum by shooting on [-5, 55]: roots = (n pi/L)^2, none <= 0", "shooting+bisection",
    [round(r, 8) for r in roots], [round(e, 8) for e in expect],
    len(roots) == len(expect) and all(abs(r - e) < 1e-7 for r, e in zip(roots, expect)))

# summary
summary = {"count": len(OUT), "passed": sum(1 for o in OUT if o["pass"]), "failed": [o["name"] for o in OUT if not o["pass"]]}
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, "recompute_out.json"), "w", encoding="utf-8") as fh:
    json.dump({"summary": summary, "checks": OUT}, fh, indent=1)
print(json.dumps(summary))
for o in OUT:
    if not o["pass"]:
        print("FAIL", o)
