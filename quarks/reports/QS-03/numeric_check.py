# -*- coding: utf-8 -*-
"""QS-03 numeric cross-checks (standard library only): independent routes for the electric statements proved in
Lean (quarks/Quarks/Up/Electric.lean). Model units of III-up.md section III-18: L = pi, v = 1, mu = 1
(alpha = 2/pi), s_* = 1, omega_n = n.

Routes:
  A. exact rational arithmetic: the thirds readings J_n, E_n, J_Q, I, E_Q; the least placement energies by
     enumeration of every injective placement into the modes 1..M (M = len + 4), a finite window that the Lean
     theorem extends to all modes;
  B. direct quadrature (composite Simpson in xi, uniform rectangle rule in tau over one period, which is exact
     for trigonometric polynomials of degree below the number of epochs) of the cosine-moment readout
     -2 <J[w_k]> for the six wholes of UP-T03 and UP-O2, compared with the modal values;
  C. the energy of the wave (alpha/2) int (|u_dot|^2 + v^2 |u'|^2) by quadrature at two epochs, compared with
     3, 3/2, 1; C2. the same energy against the modal floor sum_n n |J_n| for random circle waves;
  D2. the probe's work f0 int sin(n xi) u_dot_a d xi on multi-mode waves by quadrature, against f0 L Xdot_{n,a}/2;
  D. the two-axis, two-epoch probe inverse on pseudo-random modal data (fixed seed);
  E. the return multipliers e^{2 pi i J} of 2/3, -2/3 and 1;
  F. the same-mode coherent sums of III-29 at four phases.
Usage: python -I -B numeric_check.py <out.json>
"""
import cmath
import itertools
import json
import math
import random
import sys
from fractions import Fraction as Fr

PI = math.pi
ALPHA = 2.0 / PI
RESULTS = []


def record(name, value, target, tol, route):
    err = abs(value - target)
    ok = err <= tol
    RESULTS.append({"check": name, "route": route, "value": value if not isinstance(value, Fr) else str(value),
                    "target": target if not isinstance(target, Fr) else str(target),
                    "error": float(err), "tolerance": tol, "pass": ok})
    if not ok:
        raise AssertionError("FAIL %s: %r vs %r (err %.3e)" % (name, value, target, err))


def circ(n, J, phi):
    """A circle in mode n of circulation J: (n, radius, sense, phase)."""
    return (n, math.sqrt(abs(J) / n), 1 if J >= 0 else -1, phi)


def comp(c, t):
    n, r, s, phi = c
    X = (r * math.cos(n * t + phi), s * r * math.sin(n * t + phi))
    V = (-r * n * math.sin(n * t + phi), s * r * n * math.cos(n * t + phi))
    return X, V


def wave_at(wave, xi, t):
    u = [0.0, 0.0]; ud = [0.0, 0.0]; ux = [0.0, 0.0]
    for c in wave:
        n = c[0]
        X, V = comp(c, t)
        s, cs = math.sin(n * xi), n * math.cos(n * xi)
        for a in (0, 1):
            u[a] += s * X[a]; ud[a] += s * V[a]; ux[a] += cs * X[a]
    return u, ud, ux


def simpson(f, a, b, N):
    h = (b - a) / N
    acc = f(a) + f(b)
    for i in range(1, N):
        acc += (4 if i % 2 else 2) * f(a + i * h)
    return acc * h / 3


def readout(wave, k, N=512, M=48):
    """-2 times the period average of alpha int cos(2 k xi) eps(u, u_dot) d xi."""
    acc = 0.0
    for j in range(M):
        t = 2 * PI * j / M
        def f(xi):
            u, ud, _ = wave_at(wave, xi, t)
            return ALPHA * math.cos(2 * k * xi) * (u[0] * ud[1] - u[1] * ud[0])
        acc += simpson(f, 0.0, PI, N)
    return -2 * acc / M


def wave_energy(wave, t, N=512):
    def f(xi):
        _, ud, ux = wave_at(wave, xi, t)
        return 0.5 * ALPHA * (ud[0] ** 2 + ud[1] ** 2 + ux[0] ** 2 + ux[1] ** 2)
    return simpson(f, 0.0, PI, N)


def main(out):
    # A. exact arithmetic
    J = [Fr(2, 3), Fr(2, 3), Fr(-1, 3)]
    E = [n * abs(j) for n, j in zip((1, 2, 3), J)]
    record("thirds J_Q", sum(J), Fr(1), 0, "A exact")
    record("thirds E_n", E[0] + 10 * E[1] + 100 * E[2], Fr(2, 3) + 10 * Fr(4, 3) + 100, 0, "A exact")
    record("thirds I = sum E_n/omega_n", sum(e / n for e, n in zip(E, (1, 2, 3))), Fr(5, 3), 0, "A exact")
    record("thirds E_Q", sum(E), Fr(3), 0, "A exact")
    lists = {"thirds proton": ([Fr(2, 3), Fr(2, 3), Fr(-1, 3)], Fr(3)),
             "halves": ([Fr(1, 2), Fr(1, 2)], Fr(3, 2)),
             "single circle": ([Fr(1)], Fr(1)),
             "thirds neutron": ([Fr(2, 3), Fr(-1, 3), Fr(-1, 3)], Fr(7, 3)),
             "pi+": ([Fr(2, 3), Fr(1, 3)], Fr(4, 3)),
             "Delta++": ([Fr(2, 3)] * 3, Fr(4)),
             "deuteron as six shares": ([Fr(2, 3), Fr(2, 3), Fr(-1, 3), Fr(2, 3), Fr(-1, 3), Fr(-1, 3)], Fr(9))}
    for name, (c, target) in lists.items():
        M = len(c) + 4
        best = min(sum(m * abs(x) for m, x in zip(p, c)) for p in itertools.permutations(range(1, M + 1), len(c)))
        record("least placement energy, %s (modes 1..%d)" % (name, M), best, target, 0, "A exact enumeration")
    # B. quadrature of the cosine-moment readout
    wholes = {"thirds proton": ([circ(1, 2/3, 0), circ(2, 2/3, PI/2), circ(3, -1/3, PI)], [2/3, 2/3, -1/3, 0]),
              "halves": ([circ(1, 1/2, 0), circ(2, 1/2, 0)], [1/2, 1/2, 0, 0]),
              "single circle": ([circ(1, 1, 0)], [1, 0, 0, 0]),
              "thirds neutron": ([circ(1, 2/3, 0), circ(2, -1/3, PI/2), circ(3, -1/3, PI)], [2/3, -1/3, -1/3, 0]),
              "Delta++": ([circ(1, 2/3, 0), circ(2, 2/3, PI/2), circ(3, 2/3, PI)], [2/3, 2/3, 2/3, 0]),
              "antiproton": ([circ(1, -2/3, 0), circ(2, -2/3, PI/2), circ(3, 1/3, PI)], [-2/3, -2/3, 1/3, 0])}
    for name, (wv, target) in wholes.items():
        for k in (1, 2, 3, 4):
            record("readout %s k=%d" % (name, k), readout(wv, k), target[k - 1], 1e-9,
                   "B Simpson N=512 in xi, 48 epochs in tau")
    # C. energies of the wave at two epochs
    for name, target in (("thirds proton", 3.0), ("halves", 1.5), ("single circle", 1.0)):
        for t in (0.0, 1.37):
            record("wave energy %s t=%.2f" % (name, t), wave_energy(wholes[name][0], t), target, 1e-9,
                   "C Simpson N=512")
    # D. probe inverse on pseudo-random data
    rnd = random.Random(20261130)
    for trial in range(5):
        v, L, f0, alpha = rnd.uniform(0.5, 2), rnd.uniform(0.5, 3), rnd.uniform(-2, 2) or 1.0, rnd.uniform(0.1, 2)
        n = rnd.randint(1, 5)
        a1, a2, d1, d2 = (rnd.uniform(-1, 1) for _ in range(4))
        w = n * PI * v / L
        X = lambda a, d, t: a * math.cos(w * t) + d * math.sin(w * t)
        V = lambda a, d, t: w * (-a * math.sin(w * t) + d * math.cos(w * t))
        t0 = rnd.uniform(-3, 3)
        q = t0 + PI / (2 * w)
        P1 = lambda t: f0 * L * V(a1, d1, t) / 2
        P2 = lambda t: f0 * L * V(a2, d2, t) / 2
        Jn = alpha * L / 2 * (X(a1, d1, 0) * V(a2, d2, 0) - X(a2, d2, 0) * V(a1, d1, 0))
        Jinv = alpha * L / 2 * (4 / ((f0 * L) ** 2 * w)) * (P2(q) * P1(t0) - P1(q) * P2(t0))
        record("probe inverse J_n trial %d" % trial, Jinv, Jn, 1e-12, "D closed form, double precision")
        record("probe inverse X_n,1 trial %d" % trial, -(2 * P1(q) / (f0 * L * w)), X(a1, d1, t0), 1e-12,
               "D closed form, double precision")
    # D2. the probe's work on a multi-mode wave, by quadrature of f0 int sin(n xi) u_dot_a d xi (model units)
    for trial in range(4):
        modes = [1, 2, 3, 5]
        data = {m: [rnd.uniform(-1, 1) for _ in range(4)] for m in modes}   # a1, a2, d1, d2 per mode
        t = rnd.uniform(-2, 2)
        f0 = rnd.uniform(0.5, 2)
        def udot(axis, xi):
            acc = 0.0
            for m, (a1, a2, d1, d2) in data.items():
                a, d = (a1, d1) if axis == 0 else (a2, d2)
                acc += math.sin(m * xi) * m * (-a * math.sin(m * t) + d * math.cos(m * t))
            return acc
        for n in (1, 2, 3, 4, 5):
            for axis in (0, 1):
                work = f0 * simpson(lambda xi: math.sin(n * xi) * udot(axis, xi), 0.0, PI, 512)
                if n in data:
                    a1, a2, d1, d2 = data[n]
                    a, d = (a1, d1) if axis == 0 else (a2, d2)
                    target = f0 * PI * n * (-a * math.sin(n * t) + d * math.cos(n * t)) / 2
                else:
                    target = 0.0
                record("probe work on the wave trial %d n=%d axis %d" % (trial, n, axis + 1), work, target, 1e-9,
                       "D2 Simpson N=512 of the probe force against the wave")
    # C2. the energy of a multi-mode wave bounds the floor sum_n n |J_n| (Q-09 summed), model units
    for trial in range(4):
        wv = [circ(1, rnd.uniform(-1, 1), rnd.uniform(0, 6)), circ(2, rnd.uniform(-1, 1), rnd.uniform(0, 6)),
              circ(4, rnd.uniform(-1, 1), rnd.uniform(0, 6))]
        Js = {}
        for c in wv:
            X, V = comp(c, 0.0)
            Js[c[0]] = X[0] * V[1] - X[1] * V[0]
        floor = sum(n * abs(j) for n, j in Js.items())
        E = wave_energy(wv, 0.73)
        record("wave energy minus floor (circles: zero) trial %d" % trial, E - floor, 0.0, 1e-9,
               "C2 Simpson N=512 against the modal floor")
    # E. return multipliers
    m = cmath.exp(2j * PI * (2 / 3))
    record("e^{4 pi i/3} real", m.real, -0.5, 1e-15, "E cmath")
    record("e^{4 pi i/3} imag", m.imag, -math.sqrt(3) / 2, 1e-15, "E cmath")
    m = cmath.exp(2j * PI * (-2 / 3))
    record("e^{-4 pi i/3} imag", m.imag, math.sqrt(3) / 2, 1e-15, "E cmath")
    record("whole return", abs(cmath.exp(2j * PI * 1) - 1), 0.0, 1e-15, "E cmath")
    # F. same-mode coherent sums (mode 1)
    for phi in (0.0, PI / 3, PI / 2, PI):
        X = [0.0, 0.0]; V = [0.0, 0.0]
        for c in (circ(1, 2/3, 0.0), circ(1, 2/3, phi)):
            x, vv = comp(c, 0.41)
            X = [X[0] + x[0], X[1] + x[1]]; V = [V[0] + vv[0], V[1] + vv[1]]
        Jt = X[0] * V[1] - X[1] * V[0]
        record("two ups phi=%.4f J" % phi, Jt, (2/3) * (2 + 2 * math.cos(phi)), 1e-12, "F direct")
    json.dump({"unit": "QS-03", "units": "model units of III-up.md section III-18 (L = pi, v = mu = s_* = 1, "
               "alpha = 2/pi, omega_n = n)", "checks": RESULTS, "passed": sum(r["pass"] for r in RESULTS),
               "total": len(RESULTS)}, open(out, "w", encoding="utf-8", newline="\n"), indent=1, ensure_ascii=False)
    print("%d of %d checks pass" % (sum(r["pass"] for r in RESULTS), len(RESULTS)))


if __name__ == "__main__":
    main(sys.argv[1])
