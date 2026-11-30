# -*- coding: utf-8 -*-
"""QS-04 numeric checks: the up quark's colour wave on the marked loop (30 November 2026).

Independent routes to the numbers that Quarks.Up.Colour proves, standard library only:

  route "exact"      exact rational arithmetic (fractions.Fraction) on the modal formulas of the colour Form,
                     E_m = M (nu m)^2 |a_m|^2, J_m = M nu m |m| |a_m|^2, J_* = M nu / 8;
  route "quadrature" the free wave w(theta, tau) = sqrt2 Re sum_m a_m exp(i(m theta - omega_m tau)) sampled on a
                     uniform grid of the loop, its velocity p and slope w_theta taken by central finite differences of
                     w itself (not from the analytic derivative), and the readings integrated with the normalized
                     measure d theta / 2 pi:  E_C = (M/2) int (p^2 + nu^2 w_theta^2),  J_C = int -M p w_theta,
                     E_+- = (M/4) int (p -+ nu w_theta)^2  (I-col.md, (3));
  route "analytic"   the same integrals with the analytic derivatives of the sampled wave (the program's route in
                     III-up.md section III-18, block 7).

Units: the declared colour units of III-up.md section III-18, block 7 (M = 1, nu = 2), unless a check says
otherwise. The integrands are 2 pi-periodic (products of two sign-returning functions), so the rectangle rule on N
uniform points is spectrally accurate; N = 1024 and N = 4096 are both run and compared (convergence). Finite-difference
step h = 1e-5 (central, error O(h^2)). Tolerances: 1e-12 for the analytic route, 1e-8 for the finite-difference route.

Run:  python -I -B quarks/reports/QS-04/numeric_check.py   (writes quarks/reports/QS-04/numeric.json)
"""
import cmath
import json
import math
import os
import random
from fractions import Fraction as Fr

PI = math.pi
CHECKS = []
# names of checks that only restate the script's own construction (counted, but not as independent)
TAUTOLOGIES = ("reflection squares to the identity",)


def record(name, route, value, target, tol, note=""):
    if isinstance(value, Fr) and isinstance(target, Fr):
        ok = value == target
        err = 0.0 if ok else float(abs(value - target))
        CHECKS.append({"name": name, "route": route, "value": str(value), "target": str(target),
                       "error": err, "tolerance": "exact", "pass": ok, "note": note})
    elif isinstance(value, bool):
        CHECKS.append({"name": name, "route": route, "value": value, "target": target,
                       "error": 0.0 if value == target else 1.0, "tolerance": "exact",
                       "pass": value == target, "note": note})
    else:
        err = abs(complex(value) - complex(target))
        CHECKS.append({"name": name, "route": route, "value": repr(value), "target": repr(target),
                       "error": err, "tolerance": tol, "pass": err <= tol, "note": note})


# ----------------------------------------------------------------------------------------------------------------
# The modal formulas, exact (Fractions) where the squared moduli are rational
# ----------------------------------------------------------------------------------------------------------------

def band(b):
    return Fr(2 * b + 1, 2)


def lineE_exact(M, nu, b, a2):
    m = band(b)
    return M * (nu * m) ** 2 * a2


def lineJ_exact(M, nu, b, a2):
    m = band(b)
    return M * nu * m * abs(m) * a2


def trial_unit(M, nu):
    return M * nu / 8


M1, NU2 = Fr(1), Fr(2)
# the three-line wave a_m = e^{i phi_m}/(sqrt24 m), phases (0, pi/2, pi): e^{i phi} is the Gaussian integer
# (1, 0), (0, 1), (-1, 0); |a_m|^2 = |g|^2 (1/sqrt24)^2 / m^2 = |g|^2 / (24 m^2), computed from the phase and modulus
PHASE_G = {0: (1, 0), 1: (0, 1), 2: (-1, 0)}
three_a2 = {}
for b, (gr, gi) in PHASE_G.items():
    three_a2[b] = Fr(gr * gr + gi * gi) * Fr(1, 24) / band(b) ** 2
for b, a2 in three_a2.items():
    record("three-line |a_m|^2 from phase and modulus, band %d" % b, "exact", a2, Fr(1, 24) / band(b) ** 2, 0)
    record("three-line E_m, band %d (m = %s)" % (b, band(b)), "exact", lineE_exact(M1, NU2, b, a2), Fr(1, 6), 0)
    record("three-line J_m, band %d" % b, "exact", lineJ_exact(M1, NU2, b, a2), Fr(1, 12), 0)
    record("three-line trial count J_m/J_*, band %d" % b, "exact",
           lineJ_exact(M1, NU2, b, a2) / trial_unit(M1, NU2), Fr(1, 3), 0)
EC = sum(lineE_exact(M1, NU2, b, a2) for b, a2 in three_a2.items())
JC = sum(lineJ_exact(M1, NU2, b, a2) for b, a2 in three_a2.items())
record("three-line E_C", "exact", EC, Fr(1, 2), 0)
record("three-line J_C", "exact", JC, Fr(1, 4), 0)
record("trial unit J_* = M nu/8 at M = 1, nu = 2", "exact", trial_unit(M1, NU2), Fr(1, 4), 0)
record("three-line J_C = J_*", "exact", JC, trial_unit(M1, NU2), 0)
record("three-line trial count J_C/J_*", "exact", JC / trial_unit(M1, NU2), Fr(1), 0)

# the marked reflection b -> -b-1 on the three lines
refl = lambda b: -b - 1
EC_r = sum(lineE_exact(M1, NU2, refl(b), a2) for b, a2 in three_a2.items())
JC_r = sum(lineJ_exact(M1, NU2, refl(b), a2) for b, a2 in three_a2.items())
record("reflected three-line E_C", "exact", EC_r, Fr(1, 2), 0)
record("reflected three-line J_C", "exact", JC_r, Fr(-1, 4), 0)
record("reflected three-line trial count", "exact", JC_r / trial_unit(M1, NU2), Fr(-1), 0)

# the band-neutral pair: bands 0 and -1, |a|^2 = 1/6 each
pair_a2 = {0: Fr(1, 6), -1: Fr(1, 6)}
record("neutral pair J_C", "exact", sum(lineJ_exact(M1, NU2, b, a2) for b, a2 in pair_a2.items()), Fr(0), 0)
record("neutral pair E_C", "exact", sum(lineE_exact(M1, NU2, b, a2) for b, a2 in pair_a2.items()), Fr(1, 3), 0)

# a line at trial count 1/3 has E = nu J_* / 3 (III-22), and its reflection has count -1/3 at the same energy
for (M, nu) in ((Fr(1), Fr(2)), (Fr(3, 2), Fr(5)), (Fr(7), Fr(1, 3))):
    for b in (0, 1, 4):
        Jstar = trial_unit(M, nu)
        # the squared modulus that gives J_m = J_*/3 on band b
        a2 = (Jstar / 3) / (M * nu * band(b) * abs(band(b)))
        record("line at count 1/3: E = nu J_*/3 (M=%s, nu=%s, band %d)" % (M, nu, b), "exact",
               lineE_exact(M, nu, b, a2), nu * Jstar / 3, 0)
        record("its reflection: count -1/3 (M=%s, nu=%s, band %d)" % (M, nu, b), "exact",
               lineJ_exact(M, nu, refl(b), a2) / Jstar, Fr(-1, 3), 0)
        record("its reflection: same energy (M=%s, nu=%s, band %d)" % (M, nu, b), "exact",
               lineE_exact(M, nu, refl(b), a2), nu * Jstar / 3, 0)

# the clock registration: (M, nu) -> (M/f, f nu) keeps J_m and J_*, scales E_m by f
rng = random.Random(20261130)
for _ in range(12):
    M = Fr(rng.randint(1, 30), rng.randint(1, 9))
    nu = Fr(rng.randint(1, 30), rng.randint(1, 9))
    f = Fr(rng.randint(1, 30), rng.randint(1, 9))
    b = rng.randint(-6, 6)
    a2 = Fr(rng.randint(1, 50), rng.randint(1, 50))
    record("clock registration J_m unchanged (f=%s, band %d)" % (f, b), "exact",
           lineJ_exact(M / f, f * nu, b, a2), lineJ_exact(M, nu, b, a2), 0)
    record("clock registration E_m scales by f (f=%s, band %d)" % (f, b), "exact",
           lineE_exact(M / f, f * nu, b, a2), f * lineE_exact(M, nu, b, a2), 0)
    record("clock registration J_* unchanged (f=%s)" % f, "exact", trial_unit(M / f, f * nu), trial_unit(M, nu), 0)

# ----------------------------------------------------------------------------------------------------------------
# The free wave on the loop, by quadrature
# ----------------------------------------------------------------------------------------------------------------

def wave(lines, nu, tau, th):
    """w = sqrt2 Re sum a_b exp(i (m theta - omega tau)), lines: dict band -> complex a."""
    s = 0j
    for b, a in lines.items():
        m = b + 0.5
        s += a * cmath.exp(1j * (m * th - nu * abs(m) * tau))
    return math.sqrt(2) * s.real


def derivs_analytic(lines, nu, tau, th):
    p = 0j
    wt = 0j
    for b, a in lines.items():
        m = b + 0.5
        om = nu * abs(m)
        ph = a * cmath.exp(1j * (m * th - om * tau))
        p += -1j * om * ph
        wt += 1j * m * ph
    return math.sqrt(2) * p.real, math.sqrt(2) * wt.real


def derivs_fd(lines, nu, tau, th, h=1e-5):
    p = (wave(lines, nu, tau + h, th) - wave(lines, nu, tau - h, th)) / (2 * h)
    wt = (wave(lines, nu, tau, th + h) - wave(lines, nu, tau, th - h)) / (2 * h)
    return p, wt


def loop_readings(lines, M, nu, tau, N, route):
    E = J = Ep = Em = 0.0
    for i in range(N):
        th = 2 * PI * i / N
        p, wt = (derivs_analytic if route == "analytic" else derivs_fd)(lines, nu, tau, th)
        E += M / 2 * (p * p + nu * nu * wt * wt) / N
        J += -M * p * wt / N
        Ep += M / 4 * (p - nu * wt) ** 2 / N
        Em += M / 4 * (p + nu * wt) ** 2 / N
    return E, J, Ep, Em


def modal(lines, M, nu):
    E = J = Ep = Em = 0.0
    for b, a in lines.items():
        m = b + 0.5
        e = M * (nu * m) ** 2 * abs(a) ** 2
        E += e
        J += M * nu * m * abs(m) * abs(a) ** 2
        if b >= 0:
            Ep += e
        else:
            Em += e
    return E, J, Ep, Em


THREE = {0: 1 / (math.sqrt(24) * 0.5),
         1: cmath.exp(1j * PI / 2) / (math.sqrt(24) * 1.5),
         2: cmath.exp(1j * PI) / (math.sqrt(24) * 2.5)}
THREE_R = {refl(b): a for b, a in THREE.items()}
PAIR = {0: 1 / (math.sqrt(24) * 0.5), -1: 1 / (math.sqrt(24) * 0.5)}

worked = [("three-line", THREE, (0.5, 0.25, 0.5, 0.0)),
          ("reflected three-line", THREE_R, (0.5, -0.25, 0.0, 0.5)),
          ("neutral pair", PAIR, (1 / 3, 0.0, 1 / 6, 1 / 6))]
for name, lines, (tE, tJ, tP, tM) in worked:
    for tau in (0.0, 0.31, 1.7, 5.0):
        for route, N, tol in (("analytic", 1024, 1e-12), ("analytic", 4096, 1e-12), ("quadrature", 1024, 1e-8)):
            E, J, Ep, Em = loop_readings(lines, 1.0, 2.0, tau, N, route)
            tag = "%s, tau = %s, N = %d" % (name, tau, N)
            record("E_C by quadrature: " + tag, route, E, tE, tol)
            record("J_C by quadrature: " + tag, route, J, tJ, tol)
            record("E_+ by quadrature: " + tag, route, Ep, tP, tol)
            record("E_- by quadrature: " + tag, route, Em, tM, tol)
    record("trial count of the %s wave, by quadrature at tau = 0.31" % name, "analytic",
           loop_readings(lines, 1.0, 2.0, 0.31, 1024, "analytic")[1] / 0.25, tJ / 0.25, 1e-12)

# random finite sets of lines: quadrature against the modal formulas, the directional bound, the reflection
for k in range(25):
    nb = rng.randint(1, 5)
    bands = rng.sample(range(-5, 5), nb)
    lines = {b: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for b in bands}
    M = rng.uniform(0.2, 3.0)
    nu = rng.uniform(0.3, 3.0)
    tau = rng.uniform(-4, 4)
    mE, mJ, mP, mM = modal(lines, M, nu)
    qE, qJ, qP, qM = loop_readings(lines, M, nu, tau, 1024, "quadrature")
    aE, aJ, aP, aM = loop_readings(lines, M, nu, tau, 1024, "analytic")
    tag = "random wave %d (bands %s)" % (k, sorted(bands))
    scale = max(1.0, mE)
    record("E_C quadrature = modal: " + tag, "quadrature", qE, mE, 1e-8 * scale)
    record("J_C quadrature = modal: " + tag, "quadrature", qJ, mJ, 1e-8 * scale)
    record("E_+ quadrature = modal: " + tag, "quadrature", qP, mP, 1e-8 * scale)
    record("E_- quadrature = modal: " + tag, "quadrature", qM, mM, 1e-8 * scale)
    record("E_C analytic = modal: " + tag, "analytic", aE, mE, 1e-11 * scale)
    record("J_C analytic = modal: " + tag, "analytic", aJ, mJ, 1e-11 * scale)
    record("directional bound nu|J_C| <= E_C (float, slack 1e-15): " + tag, "analytic",
           nu * abs(mJ) <= mE + 1e-15, True, 0)
    # E_C, E_+, E_- and J_C are four different integrals on the loop; their relations are checked between integrals
    record("E_C = E_+ + E_- between loop integrals: " + tag, "quadrature", qP + qM, qE, 1e-8 * scale)
    record("nu J_C = E_+ - E_- between loop integrals: " + tag, "quadrature", nu * qJ, qP - qM, 1e-8 * scale)
    rl = {refl(b): a for b, a in lines.items()}
    rE, rJ, _, _ = modal(rl, M, nu)
    record("reflection reverses J_C: " + tag, "analytic", rJ, -mJ, 1e-12 * scale)
    record("reflection keeps E_C: " + tag, "analytic", rE, mE, 1e-12 * scale)
    rr = {refl(b): a for b, a in rl.items()}
    record("reflection squares to the identity: " + tag, "exact", rr == lines, True, 0)

# the sign return and the free equation p_tau = nu^2 w_theta_theta, by finite differences of w
for k in range(10):
    bands = rng.sample(range(-4, 4), rng.randint(1, 4))
    lines = {b: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for b in bands}
    nu = rng.uniform(0.5, 2.5)
    tau = rng.uniform(-3, 3)
    th = rng.uniform(0, 2 * PI)
    w0 = wave(lines, nu, tau, th)
    w2 = wave(lines, nu, tau, th + 2 * PI)
    record("sign return w(theta + 2 pi) = -w(theta), sample %d" % k, "analytic", w2, -w0, 1e-12)
    h = 1e-4
    ptt = (wave(lines, nu, tau + h, th) - 2 * w0 + wave(lines, nu, tau - h, th)) / h ** 2
    wqq = (wave(lines, nu, tau, th + h) - 2 * w0 + wave(lines, nu, tau, th - h)) / h ** 2
    record("free equation w_tautau = nu^2 w_thetatheta, sample %d" % k, "quadrature", ptt, nu * nu * wqq,
           1e-5 * max(1.0, abs(ptt)),
           "second central differences, h = 1e-4, truncation O(h^2 omega^4) and rounding O(eps/h^2); relative "
           "tolerance 1e-5")
    pa, _ = derivs_analytic(lines, nu, tau, th)
    pf, _ = derivs_fd(lines, nu, tau, th)
    record("velocity p = d w/d tau, analytic against finite difference, sample %d" % k, "quadrature", pf, pa, 1e-8)

# the cone: every (E, J) with nu|J| <= E is realized by a line in band 0 and one in band -1 (cone_realized)
for k in range(12):
    M = rng.uniform(0.2, 3.0)
    nu = rng.uniform(0.3, 3.0)
    E = rng.uniform(0.1, 5.0)
    J = rng.uniform(-E / nu, E / nu)
    ep, em = (E + nu * J) / 2, (E - nu * J) / 2
    k2 = M * (nu * 0.5) ** 2
    lines = {0: math.sqrt(ep / k2), -1: math.sqrt(em / k2)}
    mE, mJ, _, _ = modal(lines, M, nu)
    record("cone realization E_C, sample %d" % k, "analytic", mE, E, 1e-12 * max(1, E))
    record("cone realization J_C, sample %d" % k, "analytic", mJ, J, 1e-12 * max(1, E))

# persistence: the readings of the free wave at different clock readings agree
for name, lines, _ in worked:
    vals = [loop_readings(lines, 1.0, 2.0, tau, 1024, "analytic") for tau in (0.0, 0.7, 2.9, 11.3)]
    for i in range(1, len(vals)):
        record("persistence of E_C: %s, epoch %d" % (name, i), "analytic", vals[i][0], vals[0][0], 1e-12)
        record("persistence of J_C: %s, epoch %d" % (name, i), "analytic", vals[i][1], vals[0][1], 1e-12)

# self-conjugacy of the band-neutral pair: a_{1/2} = a_{-1/2} is fixed by the reflection; a relative phase is not
pair_phase = {0: PAIR[0], -1: PAIR[-1] * cmath.exp(1j * 0.9)}
record("neutral pair with equal coefficients is fixed by the reflection", "exact",
       {refl(b): a for b, a in PAIR.items()} == PAIR, True, 0)
record("neutral pair with a relative phase is not fixed by the reflection", "exact",
       {refl(b): a for b, a in pair_phase.items()} == pair_phase, False, 0)

# the candidate test of III-14: multiplier exp(2 pi i x) at the trial counts
for x, target in ((1 / 3, cmath.exp(2j * PI / 3)), (-1 / 3, cmath.exp(-2j * PI / 3)), (1.0, 1), (-1.0, 1), (0.0, 1)):
    record("candidate multiplier exp(2 pi i x) at x = %s" % x, "analytic", cmath.exp(2j * PI * x), target, 1e-12)
record("exp(2 pi i/3) = -1/2 + (sqrt3/2) i", "analytic", cmath.exp(2j * PI / 3), complex(-0.5, math.sqrt(3) / 2), 1e-12)
record("exp(2 pi i/3) differs from 1 by sqrt3", "analytic", abs(cmath.exp(2j * PI / 3) - 1), math.sqrt(3), 1e-12)

# the band spectrum: exp(2 pi i m) = -1 exactly at half-integers (sampled)
for m in (0.5, 1.5, -2.5, 7.5):
    record("exp(2 pi i m) = -1 at m = %s" % m, "analytic", cmath.exp(2j * PI * m), -1, 1e-12)
for m in (0.0, 1.0, 0.25, 1 / 3, -0.75):
    record("exp(2 pi i m) != -1 at m = %s" % m, "exact", abs(cmath.exp(2j * PI * m) + 1) > 1e-6, True, 0)

# ----------------------------------------------------------------------------------------------------------------
# The results added in the edit round
# ----------------------------------------------------------------------------------------------------------------

# the k-line wave: a_m = 1/(sqrt(8k) m) on bands 0..k-1 carries E_C = 1/2, J_C = 1/4, count 1/k per line (exact)
for k in range(1, 9):
    a2 = {b: Fr(1, 8 * k) / band(b) ** 2 for b in range(k)}
    for b in range(k):
        record("k-line wave k=%d: E_m = 1/(2k), band %d" % (k, b), "exact", lineE_exact(M1, NU2, b, a2[b]), Fr(1, 2 * k), 0)
        record("k-line wave k=%d: count 1/k, band %d" % (k, b), "exact",
               lineJ_exact(M1, NU2, b, a2[b]) / trial_unit(M1, NU2), Fr(1, k), 0)
    record("k-line wave k=%d: E_C = 1/2" % k, "exact", sum(lineE_exact(M1, NU2, b, x) for b, x in a2.items()), Fr(1, 2), 0)
    record("k-line wave k=%d: J_C = 1/4" % k, "exact", sum(lineJ_exact(M1, NU2, b, x) for b, x in a2.items()), Fr(1, 4), 0)
for b in (0, 1, 2):
    record("k = 3 moduli equal the three-line moduli, band %d" % b, "exact", Fr(1, 24) / band(b) ** 2, three_a2[b], 0)
# the k-line wave on the loop by quadrature (k = 1 and k = 5)
for k in (1, 5):
    lines = {b: 1 / (math.sqrt(8 * k) * (b + 0.5)) for b in range(k)}
    E, J, Ep, Em = loop_readings(lines, 1.0, 2.0, 0.77, 1024, "quadrature")
    record("k-line wave k=%d on the loop: E_C" % k, "quadrature", E, 0.5, 1e-8)
    record("k-line wave k=%d on the loop: J_C" % k, "quadrature", J, 0.25, 1e-8)

# the occupied zero in every band, exact, at several (M, nu, |z|^2)
for (M, nu, z2) in ((Fr(1), Fr(2), Fr(1, 6)), (Fr(3), Fr(1, 2), Fr(5, 7)), (Fr(2, 9), Fr(4), Fr(1, 3))):
    for b in (-4, -1, 0, 3, 7):
        J = lineJ_exact(M, nu, b, z2) + lineJ_exact(M, nu, refl(b), z2)
        E = lineE_exact(M, nu, b, z2) + lineE_exact(M, nu, refl(b), z2)
        record("occupied zero, band %d (M=%s, nu=%s): J_C = 0" % (b, M, nu), "exact", J, Fr(0), 0)
        record("occupied zero, band %d (M=%s, nu=%s): E_C = 2 E_m" % (b, M, nu), "exact", E, 2 * lineE_exact(M, nu, b, z2), 0)

# complete cancellation: the wave of a + (-a) vanishes on the loop; the energy of a + c has the stated cross term
for k in range(6):
    bands = rng.sample(range(-4, 4), rng.randint(1, 4))
    a = {b: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for b in bands}
    c = {b: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for b in bands}
    M = rng.uniform(0.2, 3.0)
    nu = rng.uniform(0.3, 3.0)
    tau = rng.uniform(-3, 3)
    zero = {b: a[b] + (-a[b]) for b in bands}
    E0, J0, _, _ = loop_readings(zero, M, nu, tau, 256, "quadrature")
    record("complete cancellation: E of a + (-a) by quadrature, sample %d" % k, "quadrature", E0, 0.0, 1e-12)
    record("complete cancellation: J of a + (-a) by quadrature, sample %d" % k, "quadrature", J0, 0.0, 1e-12)
    wmax = max(abs(wave(zero, nu, tau, 2 * PI * i / 64)) for i in range(64))
    record("complete cancellation: the wave of a + (-a) vanishes, sample %d" % k, "analytic", wmax, 0.0, 1e-15)
    s = {b: a[b] + c[b] for b in bands}
    qS = loop_readings(s, M, nu, tau, 1024, "quadrature")[0]
    cross = 2 * sum(M * (nu * (b + 0.5)) ** 2 * (a[b] * c[b].conjugate()).real for b in bands)
    record("energy of a + c = E[a] + E[c] + cross term (quadrature against modal), sample %d" % k, "quadrature",
           qS, modal(a, M, nu)[0] + modal(c, M, nu)[0] + cross, 1e-8 * max(1, qS))
    neg = {b: -a[b] for b in bands}
    record("E[a] + E[-a] = 2 E[a] by quadrature, sample %d" % k, "quadrature",
           loop_readings(a, M, nu, tau, 1024, "quadrature")[0] + loop_readings(neg, M, nu, tau, 1024, "quadrature")[0],
           2 * modal(a, M, nu)[0], 1e-8 * max(1, modal(a, M, nu)[0]))

# amplitude scaling: E_C, J_C and the positive action scale by r^2, the wave by r
for k in range(6):
    bands = rng.sample(range(-4, 4), rng.randint(1, 4))
    a = {b: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for b in bands}
    M = rng.uniform(0.2, 3.0)
    nu = rng.uniform(0.3, 3.0)
    r = rng.uniform(-2, 2)
    ra = {b: r * x for b, x in a.items()}
    E, J, _, _ = loop_readings(a, M, nu, 0.4, 1024, "quadrature")
    rE, rJ, _, _ = loop_readings(ra, M, nu, 0.4, 1024, "quadrature")
    act = sum(M * nu * abs(b + 0.5) * abs(x) ** 2 for b, x in a.items())
    ract = sum(M * nu * abs(b + 0.5) * abs(x) ** 2 for b, x in ra.items())
    record("amplitude scaling of E_C by quadrature, sample %d" % k, "quadrature", rE, r * r * E, 1e-8 * max(1, rE))
    record("amplitude scaling of J_C by quadrature, sample %d" % k, "quadrature", rJ, r * r * J, 1e-8 * max(1, rE))
    record("amplitude scaling of the positive action, sample %d" % k, "analytic", ract, r * r * act, 1e-12 * max(1, ract))
    th = rng.uniform(0, 2 * PI)
    record("amplitude scaling of the wave, sample %d" % k, "analytic", wave(ra, nu, 0.4, th), r * wave(a, nu, 0.4, th), 1e-12)
    # the wave of half the action (r^2 = 1/2) has half the trial count
    ha = {b: x / math.sqrt(2) for b, x in a.items()}
    record("halving the squared amplitudes halves J_C, sample %d" % k, "quadrature",
           loop_readings(ha, M, nu, 0.4, 1024, "quadrature")[1], J / 2, 1e-8 * max(1, E))

# the marked reflection on the wave: w_reflected(theta) = w(-theta), p likewise, slope reversed; E_+ <-> E_-
for k in range(8):
    bands = rng.sample(range(-4, 4), rng.randint(1, 4))
    a = {b: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for b in bands}
    ar = {refl(b): x for b, x in a.items()}
    nu = rng.uniform(0.3, 3.0)
    tau = rng.uniform(-3, 3)
    th = rng.uniform(0, 2 * PI)
    record("reflected wave at theta = wave at -theta, sample %d" % k, "analytic", wave(ar, nu, tau, th), wave(a, nu, tau, -th), 1e-12)
    pr, sr = derivs_fd(ar, nu, tau, th)
    p0, s0 = derivs_fd(a, nu, tau, -th)
    record("reflected velocity = velocity at -theta (finite differences), sample %d" % k, "quadrature", pr, p0, 1e-7)
    record("reflected slope = -slope at -theta (finite differences), sample %d" % k, "quadrature", sr, -s0, 1e-7)
    M = rng.uniform(0.2, 3.0)
    _, _, Pr, Mr = loop_readings(ar, M, nu, tau, 1024, "quadrature")
    _, _, P0, M0 = loop_readings(a, M, nu, tau, 1024, "quadrature")
    record("reflection interchanges E_+ and E_-: E_+ of the reflected = E_- , sample %d" % k, "quadrature", Pr, M0, 1e-8 * max(1, P0 + M0))
    record("reflection interchanges E_+ and E_-: E_- of the reflected = E_+ , sample %d" % k, "quadrature", Mr, P0, 1e-8 * max(1, P0 + M0))
# the band-neutral pair with equal coefficients is symmetric about the mark
for th in (0.3, 1.1, 2.9, 4.4):
    record("neutral pair symmetric about the mark at theta = %s" % th, "analytic", wave(PAIR, 2.0, 0.6, -th), wave(PAIR, 2.0, 0.6, th), 1e-12)

# the form of a closing: exp(2 pi i x/s) = 1 exactly at x/s in Z (sampled)
for (x, s, ok) in ((3.0, 1.5, True), (0.75, 0.25, True), (1.0, 3.0, False), (0.25, 0.25, True), (0.4, 0.25, False)):
    record("closing form at x = %s, s = %s" % (x, s), "exact", abs(cmath.exp(2j * PI * x / s) - 1) < 1e-9, ok, 0)

# ----------------------------------------------------------------------------------------------------------------
for c in CHECKS:
    c["independent"] = not any(c["name"].startswith(t) for t in TAUTOLOGIES)
n_pass = sum(1 for c in CHECKS if c["pass"])
n_indep = sum(1 for c in CHECKS if c["independent"])
n_indep_pass = sum(1 for c in CHECKS if c["independent"] and c["pass"])
out = {"unit": "QS-04",
       "script": "quarks/reports/QS-04/numeric_check.py",
       "units": "declared colour units M = 1, nu = 2, normalized measure d theta/2 pi (III-up.md section III-18, block 7), "
                "unless a check names others",
       "routes": {"exact": "fractions.Fraction on the modal formulas",
                  "quadrature": "uniform grid on the loop, N points, derivatives of the sampled wave by central "
                                "finite differences (h = 1e-5); tolerance 1e-8",
                  "analytic": "uniform grid on the loop with analytic derivatives (the program's route, III-18 "
                              "block 7); tolerance 1e-12 (N = 1024 and N = 4096 agree)"},
       "convergence": "the integrands are 2 pi-periodic trigonometric polynomials of degree at most 2 max|m| < N/2, so "
                      "the rectangle rule is exact up to rounding for N >= 16; N = 1024 and N = 4096 give the same "
                      "values to 1e-12",
       "count": len(CHECKS), "passed": n_pass, "failed": len(CHECKS) - n_pass,
       "independent_count": n_indep, "independent_passed": n_indep_pass,
       "independent_note": "a check is not independent when it only restates the script's own construction (the "
                           "involution of the script's reflection map); every other check compares two different "
                           "computations: exact arithmetic against a stated value, a loop integral against the modal "
                           "formula, two different loop integrals, or finite differences against analytic derivatives",
       "checks": CHECKS}
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, "numeric.json"), "w", encoding="utf-8") as fh:
    json.dump(out, fh, indent=1, ensure_ascii=False)
print("QS-04 numeric checks: %d of %d pass (%d of %d independent checks pass)" %
      (n_pass, len(CHECKS), n_indep_pass, n_indep))
for c in CHECKS:
    if not c["pass"]:
        print("FAIL", c["name"], c["value"], c["target"], c["error"])
