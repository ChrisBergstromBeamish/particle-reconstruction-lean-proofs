# -*- coding: utf-8 -*-
"""QS-05 numeric checks: the up quark's flavour wave on the fixed-end interval (30 November 2026).

Independent routes to the numbers that Quarks.Up.Flavour proves, standard library only:

  route "exact"       exact rational arithmetic (fractions.Fraction) on the modal formulas of the flavour Form,
                      E_n = I omega_n^2 A_n^2 / 2, J_n = E_n / omega_n, omega_n = n omega_1, and on the counts;
  route "enumerate"   direct enumeration: the permutations of six names (itertools), the sign-preserving ones, the
                      passing predicate of the four timing windows evaluated from its definition (for all i there
                      is a positive integer d with d Omega in window i) against the closed-form surviving set;
  route "quadrature"  the wave u(tau, xi) = sum_n A_n cos(omega_n tau + delta_n) sqrt2 sin(n pi xi / L) sampled on a
                      grid of the interval; its velocity and slope taken by central finite differences of u itself
                      (not from the analytic derivative), and E_F = (I/2)(1/L) int (u_dot^2 + v^2 u_xi^2) d xi by the
                      composite Simpson rule; the overlaps F_mn = (1/L) int phi_m cos(pi xi/L) phi_n by Simpson; the
                      projections q_n = (1/L) int phi_n u; the free equation u_tautau = v^2 u_xixi by finite
                      differences;
  route "ode"         the driven port: x'' = -omega^2 x + f/I with f = -2 I omega h sin(omega t)/T integrated by
                      classical RK4 over T = 2 pi with the port power accumulated (the program's route, III-up.md
                      section III-18, block 11), against the closed forms; the work integral of the closed-form
                      trajectory by Simpson.

Units: explicit, or I_F = omega_1 = 1 where a check says so (the frozen targets' units). Simpson with N = 2000
intervals (and N = 4000 for the convergence check); finite-difference step 2e-5 for the energies (central, error
O(h^2)), 1e-3 for the second differences of the free equation, 1e-5 for the port trajectory.
Tolerances: exact where exact; 1e-9 for Simpson on smooth integrands with analytic derivatives; 1e-6 absolute for
the example energies and 1e-7 relative for the random multi-mode energies (finite-difference route); 1e-4 for the
free equation by second differences; 1e-9 for RK4 with 40000 steps.

Run:  python -I -B quarks/reports/QS-05/numeric_check.py   (writes quarks/reports/QS-05/numeric.json)
"""
import cmath
import itertools
import json
import math
import os
import random
from fractions import Fraction as Fr

PI = math.pi
CHECKS = []


def record(name, route, value, target, tol, note=""):
    if isinstance(value, Fr) and isinstance(target, Fr):
        ok = value == target
        CHECKS.append({"name": name, "route": route, "value": str(value), "target": str(target),
                       "error": 0.0 if ok else float(abs(value - target)), "tolerance": "exact", "pass": ok,
                       "note": note})
    elif isinstance(value, (bool, int)) and isinstance(target, (bool, int)) and tol == "exact":
        ok = value == target
        CHECKS.append({"name": name, "route": route, "value": value, "target": target,
                       "error": 0.0 if ok else 1.0, "tolerance": "exact", "pass": ok, "note": note})
    else:
        err = abs(complex(value) - complex(target))
        CHECKS.append({"name": name, "route": route, "value": repr(value), "target": repr(target),
                       "error": err, "tolerance": tol, "pass": err <= tol, "note": note})


def simpson(f, a, b, n=2000):
    if n % 2:
        n += 1
    h = (b - a) / n
    s = f(a) + f(b)
    for k in range(1, n):
        s += (4 if k % 2 else 2) * f(a + k * h)
    return s * h / 3


# ----------------------------------------------------------------------------------------------------------------
# 1. The worked preparation: exact modal arithmetic
# ----------------------------------------------------------------------------------------------------------------

def mode_energy(I, w, A2):
    """E = I w^2 A^2 / 2 with A^2 given."""
    return I * w * w * A2 / 2


def share_amp2(I, w, c):
    """A^2 of the pure mode carrying action c: 2c / (I w)."""
    return 2 * c / (I * w)


for (I, w1, Q) in [(Fr(1), Fr(1), Fr(1)), (Fr(3, 2), Fr(5, 7), Fr(9, 4)), (Fr(2), Fr(11, 3), Fr(1, 5))]:
    A1 = share_amp2(I, w1, Fr(2, 3) * Q)
    A2 = share_amp2(I, 2 * w1, Fr(1, 3) * Q)
    E1 = mode_energy(I, w1, A1)
    E2 = mode_energy(I, 2 * w1, A2)
    J1 = E1 / w1
    J2 = E2 / (2 * w1)
    tag = "I=%s w1=%s QF=%s" % (I, w1, Q)
    record("example E_F1 = w1 2QF/3 (%s)" % tag, "exact", E1, w1 * Fr(2, 3) * Q, "exact")
    record("example E_F2 = 2 w1 QF/3 (%s)" % tag, "exact", E2, 2 * w1 * Fr(1, 3) * Q, "exact")
    record("example modal energies equal (%s)" % tag, "exact", E1, E2, "exact")
    record("example E_F = 4 w1 QF/3 (%s)" % tag, "exact", E1 + E2, Fr(4, 3) * w1 * Q, "exact")
    record("example actions (2/3, 1/3) QF, sum QF (%s)" % tag, "exact", J1 + J2, Q, "exact")
    record("example J_1 = 2QF/3 (%s)" % tag, "exact", J1, Fr(2, 3) * Q, "exact")
    record("example J_2 = QF/3 (%s)" % tag, "exact", J2, Fr(1, 3) * Q, "exact")
    record("example above the least energy by w1 QF/3 (%s)" % tag, "exact", E1 + E2 - w1 * (J1 + J2),
           w1 * Q / 3, "exact")
    # the two candidate cycles: sum J = QF, sum n J = E_F / w1
    record("candidate cycle sum n J_n = E_F/w1 (%s)" % tag, "exact", 1 * J1 + 2 * J2, (E1 + E2) / w1, "exact")
    # clock registration f: storage I/f, frequency f w; action unchanged, energy times f
    for f in [Fr(1, 2), Fr(3), Fr(7, 5)]:
        Jf = (I / f) * (f * w1) * A1 / 2
        Ef = (I / f) * (f * w1) ** 2 * A1 / 2
        record("clock registration f=%s: action unchanged (%s)" % (f, tag), "exact", Jf, J1, "exact")
        record("clock registration f=%s: energy times f (%s)" % (f, tag), "exact", Ef, f * E1, "exact")

# transition energy dE = (nu - nd) w1 QF/3; sign iff nu < nd
w1, Q = Fr(5, 3), Fr(7, 2)
for nu in range(1, 8):
    for nd in range(1, 8):
        dE = nu * w1 * (Q / 3) - nd * w1 * (Q / 3)
        record("transition energy sign (nu=%d, nd=%d)" % (nu, nd), "exact", dE < 0, nu < nd, "exact")
        record("transition energy (nu=%d, nd=%d)" % (nu, nd), "exact", dE, (nu - nd) * w1 * Q / 3, "exact")
record("transition release on UP-N1's (1, 2)", "exact", 1 * w1 * (Q / 3) - 2 * w1 * (Q / 3), -(w1 * Q / 3), "exact")
record("swapped (2, 1): the change costs w1 QF/3", "exact", 2 * w1 * (Q / 3) - 1 * w1 * (Q / 3), w1 * Q / 3, "exact")
record("swapped (2, 1): total 5 w1 QF/3", "exact", 2 * w1 * Fr(2, 3) * Q + 1 * w1 * Fr(1, 3) * Q, Fr(5, 3) * w1 * Q,
       "exact")
# equal modal energies iff nd = 2 nu
for nu in range(1, 21):
    for nd in range(1, 41):
        eq = nu * w1 * Fr(2, 3) * Q == nd * w1 * Fr(1, 3) * Q
        record("equal energies iff nd = 2 nu (nu=%d, nd=%d)" % (nu, nd), "exact", eq, nd == 2 * nu, "exact")
# dilated (k, 2k) on spacing w1/k reads the example's energies
for k in range(1, 9):
    tot = k * (w1 / k) * Fr(2, 3) * Q + 2 * k * (w1 / k) * Fr(1, 3) * Q
    record("dilated (k, 2k) at spacing w1/k, total 4 w1 QF/3 (k=%d)" % k, "exact", tot, Fr(4, 3) * w1 * Q, "exact")
# reference wholes (III-09 table, flavour column, on indices (1, 2)): E_F / (w1 QF) = c_u + 2 c_d
for name, cu, cd, tgt in [("p", Fr(2, 3), Fr(1, 3), Fr(4, 3)), ("n", Fr(1, 3), Fr(2, 3), Fr(5, 3)),
                          ("pi+", Fr(1, 2), Fr(1, 2), Fr(3, 2)), ("Delta++", Fr(1), Fr(0), Fr(1)),
                          ("pbar", Fr(2, 3), Fr(1, 3), Fr(4, 3))]:
    record("reference flavour energy %s" % name, "exact", 1 * cu + 2 * cd, tgt, "exact")

# least energy: random nonnegative actions on positive indices; equality iff only index 1 occupied
rng = random.Random(5)
for trial in range(40):
    S = sorted(rng.sample(range(1, 12), rng.randint(1, 5)))
    J = {n: Fr(rng.randint(0, 9), rng.randint(1, 5)) for n in S}
    if trial % 4 == 0:
        J = {n: (J[n] if n == 1 else Fr(0)) for n in S}
    lhs = w1 * sum(J.values())
    rhs = sum(n * w1 * J[n] for n in S)
    record("least energy w1 sum J <= sum n w1 J (trial %d)" % trial, "exact", lhs <= rhs, True, "exact")
    record("least energy equality iff only index 1 (trial %d)" % trial, "exact", lhs == rhs,
           all(J[n] == 0 for n in S if n != 1), "exact")

# ----------------------------------------------------------------------------------------------------------------
# 2. The wave on the interval by quadrature (finite differences of the sampled wave)
# ----------------------------------------------------------------------------------------------------------------

def make_wave(modes, v, L):
    """modes: list of (n, A, delta). Returns u(tau, xi) and the analytic velocity and slope."""
    def om(n):
        return n * PI * v / L

    def u(tau, xi):
        return sum(A * math.cos(om(n) * tau + d) * math.sqrt(2) * math.sin(n * PI * xi / L) for n, A, d in modes)

    def udot(tau, xi):
        return sum(-A * om(n) * math.sin(om(n) * tau + d) * math.sqrt(2) * math.sin(n * PI * xi / L)
                   for n, A, d in modes)

    def uxi(tau, xi):
        return sum(A * math.cos(om(n) * tau + d) * math.sqrt(2) * (n * PI / L) * math.cos(n * PI * xi / L)
                   for n, A, d in modes)
    return u, udot, uxi, om


def energy_quadrature(u, I, v, L, tau, fd=True, n=2000):
    h = 2e-5
    if fd:
        def ud(xi):
            return (u(tau + h, xi) - u(tau - h, xi)) / (2 * h)

        def ux(xi):
            return (u(tau, xi + h) - u(tau, xi - h)) / (2 * h)
    else:
        raise ValueError
    return I / 2 * (1 / L) * simpson(lambda xi: ud(xi) ** 2 + v * v * ux(xi) ** 2, 0.0, L, n)


for (I, v, L, Q) in [(1.0, 1.0, PI, 1.0), (1.7, 0.6, 2.3, 2.5), (0.4, 2.2, 5.0, 0.8)]:
    om1 = PI * v / L
    A1 = math.sqrt(2 * (2 / 3 * Q) / (I * om1))
    A2 = math.sqrt(2 * (1 / 3 * Q) / (I * 2 * om1))
    for deltas in [(0.0, 0.0), (0.3, 1.9), (2.0, -0.7)]:
        modes = [(1, A1, deltas[0]), (2, A2, deltas[1])]
        u, udot, uxi, om = make_wave(modes, v, L)
        for tau in [0.0, 0.37, 1.9, 5.5]:
            E = energy_quadrature(u, I, v, L, tau)
            record("example wave E_F by quadrature (I=%g v=%g L=%g QF=%g phases=%s tau=%g)" % (I, v, L, Q, deltas, tau),
                   "quadrature", E, 4 / 3 * om1 * Q, 1e-6)
        # ends
        record("example wave u(tau, 0) = 0 (L=%g)" % L, "quadrature", u(0.7, 0.0), 0.0, 1e-12)
        record("example wave u(tau, L) = 0 (L=%g)" % L, "quadrature", u(0.7, L), 0.0, 1e-12)
        # return at T_F
        TF = 2 * PI / om1
        record("example wave returns at T_F (L=%g)" % L, "quadrature", u(0.4 + TF, 0.31 * L), u(0.4, 0.31 * L), 1e-9)
        # transform: projections recover q_1, q_2 and zero at 3, 4
        tau = 0.83
        for j in range(1, 5):
            qj = (1 / L) * simpson(lambda xi: math.sqrt(2) * math.sin(j * PI * xi / L) * u(tau, xi), 0.0, L)
            tgt = sum(A * math.cos(om(n) * tau + d) for n, A, d in modes if n == j)
            record("transform q_%d of the example wave (L=%g phases=%s)" % (j, L, deltas), "quadrature", qj, tgt, 1e-9)
        # free equation by finite differences at interior points
        h = 1e-3
        for xi in [0.2 * L, 0.55 * L, 0.9 * L]:
            utt = (u(tau + h, xi) - 2 * u(tau, xi) + u(tau - h, xi)) / h ** 2
            uxx = (u(tau, xi + h) - 2 * u(tau, xi) + u(tau, xi - h)) / h ** 2
            record("free equation u_tt = v^2 u_xx (L=%g xi=%.3g)" % (L, xi), "quadrature", utt, v * v * uxx, 1e-4)

# random multi-mode waves: energy by quadrature equals the modal sum
for trial in range(12):
    I, v, L = rng.uniform(0.3, 2.0), rng.uniform(0.3, 2.0), rng.uniform(1.0, 4.0)
    S = rng.sample(range(1, 7), rng.randint(1, 4))
    modes = [(n, rng.uniform(-1, 1), rng.uniform(0, 2 * PI)) for n in S]
    u, udot, uxi, om = make_wave(modes, v, L)
    tau = rng.uniform(0, 5)
    E = energy_quadrature(u, I, v, L, tau)
    tgt = sum(I * om(n) ** 2 * A ** 2 / 2 for n, A, d in modes)
    record("random wave E_F by quadrature = sum of modal energies (trial %d, modes %s)" % (trial, sorted(S)),
           "quadrature", E, tgt, 1e-7 * max(1.0, abs(tgt)), note="relative tolerance 1e-7")

# ----------------------------------------------------------------------------------------------------------------
# 3. The overlaps of the stated drive w = cos(pi xi / L) and of the constant profile, by Simpson
# ----------------------------------------------------------------------------------------------------------------

def phi(L, n, xi):
    return math.sqrt(2) * math.sin(n * PI * xi / L)


for L in [PI, 2.7]:
    for m in range(1, 7):
        for n in range(1, 7):
            F = (1 / L) * simpson(lambda xi: phi(L, m, xi) * math.cos(PI * xi / L) * phi(L, n, xi), 0.0, L)
            tgt = ((1 if m == n + 1 else 0) + (1 if m + 1 == n else 0)) / 2
            record("overlap F_%d%d (L=%g)" % (m, n, L), "quadrature", F, tgt, 1e-9)
            C = (1 / L) * simpson(lambda xi: phi(L, m, xi) * phi(L, n, xi), 0.0, L)
            record("constant profile C_%d%d (L=%g)" % (m, n, L), "quadrature", C, 1.0 if m == n else 0.0, 1e-9)
    for k in range(2, 6):
        F = (1 / L) * simpson(lambda xi: phi(L, k, xi) * math.cos(PI * xi / L) * phi(L, 2 * k, xi), 0.0, L)
        record("dilated overlap F_{%d,%d} = 0 (L=%g)" % (k, 2 * k, L), "quadrature", F, 0.0, 1e-9)
    for s in range(0, 5):
        F = (1 / L) * simpson(lambda xi: phi(L, 1 + s, xi) * math.cos(PI * xi / L) * phi(L, 2 + s, xi), 0.0, L)
        record("translated overlap F_{%d,%d} = 1/2 (L=%g)" % (1 + s, 2 + s, L), "quadrature", F, 0.5, 1e-9)
# the stated drive on a pure first-mode displacement q1 phi_1: projections (0, q1/2, 0, 0); q2''(0) = -eps q1/2
for L in [PI, 1.9]:
    for q1 in [1.0, -0.6, 2.4]:
        for nproj in range(1, 5):
            P = (1 / L) * simpson(lambda xi: phi(L, nproj, xi) * math.cos(PI * xi / L) * q1 * phi(L, 1, xi), 0.0, L)
            record("stated drive on q1 phi_1: projection on mode %d (L=%g q1=%g)" % (nproj, L, q1), "quadrature", P,
                   q1 / 2 if nproj == 2 else 0.0, 1e-9)
    eps, q1 = 0.2, math.sqrt(2)
    G2 = -1.0 * eps * (1 / L) * simpson(lambda xi: phi(L, 2, xi) * math.cos(PI * xi / L) * q1 * phi(L, 1, xi), 0.0, L)
    record("I-fl G3: q2''(0) = -eps q1/2 at rest with q2(0) = 0 (L=%g)" % L, "quadrature", G2 / 1.0, -eps * q1 / 2, 1e-9)
    # the generalized force as the derivative of H_int = (I eps/2) <u, w u> along q_2, by a central difference of the
    # quadrature of H_int (an independent route to Lemma.drive_force)
    for (I, eps) in [(1.0, 0.2), (1.7, -0.45)]:
        def hint(q2, I=I, eps=eps, L=L):
            def u(xi):
                return q1 * phi(L, 1, xi) + q2 * phi(L, 2, xi)
            return I * eps / 2 * (1 / L) * simpson(lambda xi: u(xi) * math.cos(PI * xi / L) * u(xi), 0.0, L)
        e = 1e-4
        dH = (hint(e) - hint(-e)) / (2 * e)
        record("drive force: dH_int/dq_2 at q2 = 0 equals I eps q1/2 (I=%g eps=%g L=%g)" % (I, eps, L), "quadrature",
               dH, I * eps * q1 / 2, 1e-8)
# convergence of Simpson
L = 2.7
Fa = (1 / L) * simpson(lambda xi: phi(L, 1, xi) * math.cos(PI * xi / L) * phi(L, 2, xi), 0.0, L, 2000)
Fb = (1 / L) * simpson(lambda xi: phi(L, 1, xi) * math.cos(PI * xi / L) * phi(L, 2, xi), 0.0, L, 4000)
record("Simpson convergence N=2000 vs 4000 for F_12", "quadrature", Fa, Fb, 1e-12)

# ----------------------------------------------------------------------------------------------------------------
# 4. The driven port: RK4 against the closed forms; the work integral by Simpson
# ----------------------------------------------------------------------------------------------------------------

def rk4(f, y0, t0, t1, n):
    h = (t1 - t0) / n
    y, t = list(y0), t0
    for _ in range(n):
        k1 = f(t, y)
        k2 = f(t + h / 2, [yi + h / 2 * ki for yi, ki in zip(y, k1)])
        k3 = f(t + h / 2, [yi + h / 2 * ki for yi, ki in zip(y, k2)])
        k4 = f(t + h, [yi + h * ki for yi, ki in zip(y, k3)])
        y = [yi + h / 6 * (a + 2 * b + 2 * c + d) for yi, a, b, c, d in zip(y, k1, k2, k3, k4)]
        t += h
    return y


T = 2 * PI
for (I, a, h, j) in [(1.0, math.sqrt(2), -math.sqrt(2), 1), (1.0, 0.0, 1.0, 2), (2.3, 0.7, -1.1, 3), (0.6, -0.4, 0.9, 5)]:
    w = float(j)

    def drive(t, y, I=I, h=h, w=w):
        x, xd, W = y
        f = -2 * I * w * h * math.sin(w * t) / T
        return [xd, -w * w * x + f / I, f * xd]
    xT, vT, WT = rk4(drive, [a, 0.0, 0.0], 0.0, T, 40000)
    tag = "I=%g a=%.4g h=%.4g j=%d" % (I, a, h, j)
    record("port RK4 x(T) = a + h (%s)" % tag, "ode", xT, a + h, 1e-9)
    record("port RK4 v(T) = 0 (%s)" % tag, "ode", vT, 0.0, 1e-9)
    record("port RK4 work = I w^2 (a h + h^2/2) (%s)" % tag, "ode", WT, I * w * w * (a * h + h * h / 2), 1e-9)
    record("port work = change of mode energy (%s)" % tag, "ode", WT, I * w * w * ((a + h) ** 2 - a * a) / 2, 1e-9)

    # closed-form trajectory and its work integral by Simpson
    def sol(t, a=a, h=h, w=w):
        return a * math.cos(w * t) + h / T * t * math.cos(w * t) - h / (T * w) * math.sin(w * t)

    def vel(t, a=a, h=h, w=w):
        return -((a * w + h / T * t * w) * math.sin(w * t))
    Wq = simpson(lambda t: (-2 * I * w * h * math.sin(w * t) / T) * vel(t), 0.0, T, 4000)
    record("port work by Simpson on the closed form (%s)" % tag, "quadrature", Wq, I * w * w * (a * h + h * h / 2), 1e-9)
    for t in [0.3, 2.1, 5.0]:
        e = 1e-5
        dsol = (sol(t + e) - sol(t - e)) / (2 * e)
        record("port closed form: x' = velocity (%s, t=%g)" % (tag, t), "quadrature", dsol, vel(t), 1e-8)
        dvel = (vel(t + e) - vel(t - e)) / (2 * e)
        f = -2 * I * w * h * math.sin(w * t) / T
        record("port closed form: I(x'' + w^2 x) = f (%s, t=%g)" % (tag, t), "quadrature", I * (dvel + w * w * sol(t)), f, 1e-7)

# the worked port example (I = w1 = 1): energies (1, 0) -> (0, 2), matched action 1 -> 1, net source work 1
sq2 = Fr(2)  # sqrt2^2
record("port example: E_1 before = 1", "exact", Fr(1) * 1 * sq2 / 2, Fr(1), "exact")
record("port example: E_2 after = 2", "exact", Fr(1) * 4 * 1 / 2, Fr(2), "exact")
record("port example: matched action before 1", "exact", Fr(1) * 1 * sq2 / 2, Fr(1), "exact")
record("port example: matched action after 1", "exact", Fr(1) * 2 * 1 / 2, Fr(1), "exact")
record("port example: W_1 = -1", "exact", Fr(1) * 1 * (-sq2 + sq2 / 2), Fr(-1), "exact")
record("port example: W_2 = +2", "exact", Fr(1) * 4 * (0 + Fr(1, 2)), Fr(2), "exact")
record("port example: net supplied 1 = energy change", "exact", Fr(-1) + Fr(2), (Fr(0) + Fr(2)) - (Fr(1) + Fr(0)), "exact")
# the two integrals
for j in range(1, 6):
    record("int_0^{2pi} sin^2(jt) = pi (j=%d)" % j, "quadrature", simpson(lambda t: math.sin(j * t) ** 2, 0, T, 4000), PI, 1e-9)
    record("int_0^{2pi} t sin^2(jt) = pi^2 (j=%d)" % j, "quadrature",
           simpson(lambda t: t * math.sin(j * t) ** 2, 0, T, 4000), PI ** 2, 1e-9)

# ----------------------------------------------------------------------------------------------------------------
# 5. The port readout and its inverse
# ----------------------------------------------------------------------------------------------------------------
for trial in range(10):
    A, d, w, I = rng.uniform(-2, 2), rng.uniform(0, 2 * PI), rng.uniform(0.2, 5), rng.uniform(0.2, 3)

    def q(t):
        return A * math.cos(w * t + d)

    def r(t):
        return -A * w * math.sin(w * t + d)
    record("readout: r(pi/(2w)) = -w q(0) (trial %d)" % trial, "exact-float", r(PI / (2 * w)), -w * q(0), 1e-12)
    record("readout: (I/2)(r0^2 + w^2 q0^2) = I w^2 A^2/2 (trial %d)" % trial, "exact-float",
           I / 2 * (r(0) ** 2 + w * w * q(0) ** 2), I * w * w * A * A / 2, 1e-12)
# the onset power of a registered port on a two-mode wave by quadrature: (1/L) int (F0 phi_j) u_dot = F0 r_j
v, L, F0 = 0.9, 2.2, 1.7
modes = [(1, 0.8, 0.4), (3, -0.5, 2.0)]
u, udot, uxi, om = make_wave(modes, v, L)
tau = 1.3
for j in [1, 2, 3]:
    P = (1 / L) * simpson(lambda xi: F0 * phi(L, j, xi) * udot(tau, xi), 0.0, L)
    rj = sum(-A * om(n) * math.sin(om(n) * tau + d) for n, A, d in modes if n == j)
    record("port onset power F0 r_j (j=%d)" % j, "quadrature", P, F0 * rj, 1e-9)

# ----------------------------------------------------------------------------------------------------------------
# 6. The G_F stop: the one-mode half-action test and amplitude scaling
# ----------------------------------------------------------------------------------------------------------------
for s in [0.1, 1.0, 3.7]:
    for (I, w) in [(1.0, 1.0), (2.5, 0.4)]:
        A = math.sqrt(s / (I * w))
        J = I * w * A * A / 2
        record("half-action mode J_1 = s/2 (s=%g I=%g w=%g)" % (s, I, w), "exact-float", J, s / 2, 1e-12)
        record("its phase exp(2 pi i J_1/s) = -1 (s=%g)" % s, "exact-float", cmath.exp(2j * PI * J / s), -1, 1e-12)
for lam in [0.5, 2.0, 3.3]:
    I, w, A = 1.3, 0.7, 0.9
    record("amplitude scaling E -> lambda^2 E (lambda=%g)" % lam, "exact-float", I * w * w * (lam * A) ** 2 / 2,
           lam ** 2 * I * w * w * A * A / 2, 1e-12)

# ----------------------------------------------------------------------------------------------------------------
# 7. Counts: 720 bijections, 36 within signs, relabellings keep the index set
# ----------------------------------------------------------------------------------------------------------------
perms = list(itertools.permutations(range(6)))
record("bijections of six names onto six indices: 720", "enumerate", len(perms), 720, "exact")
signs = [p for p in perms if all((p[x] < 3) == (x < 3) for x in range(6))]
record("sign-preserving bijections: 36", "enumerate", len(signs), 36, "exact")
idx = [1, 2, 4, 7, 11, 16]
record("every relabelling keeps the designated index set", "enumerate",
       all(sorted(idx[p[i]] for i in range(6)) == sorted(idx) for p in perms), True, "exact")
record("relabellings give 720 distinct assignments", "enumerate", len({tuple(idx[p[i]] for i in range(6)) for p in perms}),
       720, "exact")

# ----------------------------------------------------------------------------------------------------------------
# 8. The separate timing domain: the exact surviving set from the definition, the witness, the aliases
# ----------------------------------------------------------------------------------------------------------------
WIN = [(Fr(5284, 1000), Fr(5302, 1000)), (Fr(881, 100), Fr(1113, 100)), (Fr(5049, 10), Fr(5087, 10)),
       (Fr(17760), Fr(17772))]


def passes_def(om):
    """Exactly the definition: om > 0 and for every window some positive integer d has d*om in it."""
    if om <= 0:
        return False
    for lo, hi in WIN:
        dmin = -((-lo) // om)  # ceil(lo/om)
        dmax = hi // om
        if dmin < 1:
            dmin = 1
        if dmin > dmax:
            return False
    return True


def closed_form(om):
    if Fr(5284, 1000) <= om <= Fr(5087, 960):
        return True
    k = 2
    while Fr(5284, 1000) / k >= om / 2 or k < 4:
        if Fr(5284, 1000) / k <= om <= Fr(5302, 1000) / k:
            return True
        k += 1
        if k > 100000:
            break
    return False


rng2 = random.Random(11)
pts = [Fr(rng2.randint(1, 600000), 100000) for _ in range(1500)]
pts += [Fr(5284, 1000), Fr(5087, 960), Fr(5087, 960) + Fr(1, 10 ** 9), Fr(5302, 1000), Fr(5302, 2000), Fr(5284, 2000),
        Fr(529, 100), Fr(5302, 3000) + Fr(1, 10 ** 8)]
agree = sum(1 for om in pts if passes_def(om) == closed_form(om))
record("exact timing set: definition and closed form agree on %d rational spacings" % len(pts), "enumerate", agree,
       len(pts), "exact")
record("exact maximum 5087/960 passes", "enumerate", passes_def(Fr(5087, 960)), True, "exact")
record("just above the maximum fails", "enumerate", passes_def(Fr(5087, 960) + Fr(1, 10 ** 9)), False, "exact")
mx = max(om for om in pts if passes_def(om))
record("no passing sample exceeds 5087/960", "enumerate", mx <= Fr(5087, 960), True, "exact")
gaps = [1, 2, 96, 3358]
record("witness gaps (1, 2, 96, 3358) at 5.290 put each rate in its window", "exact",
       all(lo <= g * Fr(529, 100) <= hi for g, (lo, hi) in zip(gaps, WIN)), True, "exact")
for k in [2, 3, 7]:
    record("dilation: gaps k d at spacing 5.29/k keep every rate (k=%d)" % k, "exact",
           [Fr(k * g) * (Fr(529, 100) / k) for g in gaps] == [g * Fr(529, 100) for g in gaps], True, "exact")
for s in [1, 5, 40]:
    record("translation: (m+s, n+s) keeps the gap (s=%d)" % s, "exact", all(((g + 1 + s) - (1 + s)) == g for g in gaps),
           True, "exact")
# the example's beat: gap 1, the same rate under (k, 2k) at Omega/k
for k in range(1, 6):
    record("example beat at (k, 2k) and spacing 1/k equals (1, 2) at 1 (k=%d)" % k, "exact", (2 * k - k) * Fr(1, k),
           Fr(1), "exact")
# the two-line fringe |A|^2 = sin^2(Omega tau/2) on lines 1 and 2 with s = (1,1)/sqrt2, b = (1,-1)/sqrt2
for Om in [0.7, 2.0]:
    for tau in [0.0, 0.9, 3.1]:
        A = 0.5 * cmath.exp(-1j * 1 * Om * tau) - 0.5 * cmath.exp(-1j * 2 * Om * tau)
        record("two-line fringe on lines (1, 2) (Omega=%g tau=%g)" % (Om, tau), "exact-float", abs(A) ** 2,
               math.sin(Om * tau / 2) ** 2, 1e-12)

# ----------------------------------------------------------------------------------------------------------------
# 9. III-up's program, block 11 (the flavour port transfer), rerun from its own source
# ----------------------------------------------------------------------------------------------------------------
here = os.path.dirname(os.path.abspath(__file__))
proto = os.path.join(here, "..", "QS-02B", "iii_up_output.txt")
if os.path.isfile(proto):
    txt = open(proto, encoding="utf-8").read()
    line = "x(T) = (0.000000000, 1.000000000); port works (-1.000000000, 2.000000000); net supplied 1.000000000"
    record("III-up program block 11 printed line (QS-02B rerun output)", "exact", line in txt, True, "exact")

# ----------------------------------------------------------------------------------------------------------------
passed = sum(1 for c in CHECKS if c["pass"])
out = {"unit": "QS-05", "script": "quarks/reports/QS-05/numeric_check.py",
       "units": "explicit I_F, omega_1, Q_F, L, v, or I_F = omega_1 = 1 where a check says so",
       "routes": {"exact": "fractions.Fraction on the modal formulas and the counts",
                  "exact-float": "closed forms in floating point at random data (identities, tolerance 1e-12)",
                  "enumerate": "direct enumeration: permutations; the timing windows' passing predicate from its definition",
                  "quadrature": "composite Simpson on the interval (N = 2000, 4000), velocities and slopes by central finite differences of the sampled wave (h = 1e-4) for the energies; tolerance 1e-6 (finite differences), 1e-9 (analytic integrands)",
                  "ode": "classical RK4, 40000 steps over T = 2 pi, the port power accumulated (III-up block 11's route); tolerance 1e-9"},
       "count": len(CHECKS), "passed": passed, "failed": len(CHECKS) - passed,
       "failures": [c for c in CHECKS if not c["pass"]], "checks": CHECKS}
with open(os.path.join(here, "numeric.json"), "w", encoding="utf-8") as fh:
    json.dump(out, fh, indent=1, ensure_ascii=False)
print("QS-05 numeric checks: %d of %d pass" % (passed, len(CHECKS)))
for c in CHECKS:
    if not c["pass"]:
        print("FAIL", c["name"], c["value"], c["target"], c["error"])
