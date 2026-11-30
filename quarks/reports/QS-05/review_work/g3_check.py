#!/usr/bin/env python3
"""I-fl G3a/G3b published driven endpoints, recomputed (review of QS-05): modes 1-4, q(0) = (sqrt2, 0, 0, 0),
r(0) = 0, f = 0, omega_n = n (example units I = E0 t0^2 = 1, t0 = 1), q_n'' = -n^2 q_n - eps(t) (C q)_n with
C_mn = (delta_{m,n+1} + delta_{m,n-1})/2, integrated to t = 8 by RK4 (and by a halved step as a convergence check).
Shows that the stated cosine drive moves energy to modes 3 and 4 at higher order although C_13 = C_14 = 0."""
import math
import json
import os

N = 4
C = [[0.5 if abs(a - b) == 1 else 0.0 for b in range(N)] for a in range(N)]


def run(eps_fn, steps):
    q = [math.sqrt(2), 0.0, 0.0, 0.0]
    r = [0.0] * N
    t, dt = 0.0, 8.0 / steps
    work = 0.0

    def deriv(t, q, r):
        e = eps_fn(t)
        dq = r[:]
        dr = [-(a + 1) ** 2 * q[a] - e * sum(C[a][b] * q[b] for b in range(N)) for a in range(N)]
        return dq, dr

    def epsdot(t):
        h = 1e-6
        return (eps_fn(t + h) - eps_fn(t - h)) / (2 * h)

    def hint_power(t, q):
        # source work rate (I eps_dot / 2) q^T C q  (I-fl G3)
        return 0.5 * epsdot(t) * sum(q[a] * C[a][b] * q[b] for a in range(N) for b in range(N))

    for _ in range(steps):
        p0 = hint_power(t, q)
        k1 = deriv(t, q, r)
        q2 = [q[i] + dt / 2 * k1[0][i] for i in range(N)]
        r2 = [r[i] + dt / 2 * k1[1][i] for i in range(N)]
        k2 = deriv(t + dt / 2, q2, r2)
        q3 = [q[i] + dt / 2 * k2[0][i] for i in range(N)]
        r3 = [r[i] + dt / 2 * k2[1][i] for i in range(N)]
        k3 = deriv(t + dt / 2, q3, r3)
        q4 = [q[i] + dt * k3[0][i] for i in range(N)]
        r4 = [r[i] + dt * k3[1][i] for i in range(N)]
        k4 = deriv(t + dt, q4, r4)
        pm = hint_power(t + dt / 2, q2)
        q = [q[i] + dt / 6 * (k1[0][i] + 2 * k2[0][i] + 2 * k3[0][i] + k4[0][i]) for i in range(N)]
        r = [r[i] + dt / 6 * (k1[1][i] + 2 * k2[1][i] + 2 * k3[1][i] + k4[1][i]) for i in range(N)]
        t += dt
        p1 = hint_power(t, q)
        work += dt / 6 * (p0 + 4 * pm + p1)
    E = [0.5 * (r[a] ** 2 + (a + 1) ** 2 * q[a] ** 2) for a in range(N)]
    Hint = 0.5 * eps_fn(t) * sum(q[a] * C[a][b] * q[b] for a in range(N) for b in range(N))
    return E, work, sum(E) + Hint


out = {}
for name, fn, pub in [("G3a constant 0.2", lambda t: 0.2, [0.9935270981, 0.0057416183, 4.275914e-6, 5.678380e-10, 0.0, 1.0]),
                      ("G3b pulse 0.2 sin^2(pi t/8)", lambda t: 0.2 * math.sin(math.pi * t / 8) ** 2,
                       [0.9978272268, 0.0036735916, 8.834823e-7, 4.077463e-11, 0.001501701835, 1.001501701835])]:
    E, W, tot = run(fn, 64000)
    E2, W2, tot2 = run(fn, 128000)
    out[name] = {"E_final": E, "source_work": W, "E_F_plus_Hint": tot, "halved_step_E": E2, "published": pub,
                 "max_rel_dev_E1_E2": max(abs(E[i] - pub[i]) / pub[i] for i in range(2)),
                 "E3_rel_dev": abs(E[2] - pub[2]) / pub[2], "E4_rel_dev": abs(E[3] - pub[3]) / pub[3]}
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, "g3_out.json"), "w", encoding="utf-8") as fh:
    json.dump(out, fh, indent=1)
print(json.dumps(out, indent=1))
