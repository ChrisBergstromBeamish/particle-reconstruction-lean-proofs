"""Reviewer's independent recomputation of the QS-07 decisive physics (Iron Man review).

Routes deliberately different from the producer's numeric_check.py:
  R1  circle mode: spectral (FFT) derivatives in theta and in tau over one own-clock period, Gauss-Legendre
      quadrature on [0, 2pi]; energy, mean zero of u and u_tau, free equation u_tautau = nu^2 u_thetatheta.
  R2  centre momentum: complex-step derivative dL/dV' of L(V') = (kappa/2) int (u_t^2/k(V') - k(V') nu^2 u_th^2) dmu
      at FIXED laboratory data of the mode carried at V (u_t = k(V) u_tau), then the full Legendre transform
      H = P V + int pi u_t dmu - L with pi = kappa u_t / k, using the complex-step P (not the closed form).
  R3  carried-energy coefficient: exact Hessian of the own-clock term -E k(W) in three dimensions by hyper-dual
      numbers (no finite difference); along and across the motion; and the collinear-work route dP/dV = (dH/dV)/V.
  R4  V = 3C/5 by rapidity, in exact rationals: cosh phi = 5/4, sinh phi = 3/4.
  R5  impulse relation 2 E W + W^2 - C^2 I^2 = 0 by rapidity algebra, exact rationals, and the I-in IP6 example.
  R6  redistributions: nullity of the total map by SVD, n = 1..12.
  R7  the two trial centre expressions: complex-step variation of R1 = -q E1 - E2 and R2 = -q (E1 + E2),
      Legendre H = V P - R, invariant at 0 and 0.9 C against 5 and 6.3663088257.
  R8  which centre readings read the carried total when a store is off the clock (R1 trial expression).
  R9  own-clock derivative d/dk [k L0(ydot/k)] = L0(w) - L0'(w) w for non-quadratic L0 and for a
      two-component velocity, by complex step.
"""

from fractions import Fraction as Fr
import json
import math
from pathlib import Path

import numpy as np

OUT = Path(__file__).resolve().parent / "recompute.json"
rows = []


def rec(route, name, value, target, tol=None, note=""):
    if tol is None:  # exact
        ok = value == target
        rows.append(dict(route=route, name=name, value=str(value), target=str(target), passed=bool(ok), note=note))
    else:
        err = abs(complex(value) - complex(target))
        ok = err <= tol
        rows.append(dict(route=route, name=name, value=float(np.real(value)), target=float(np.real(target)),
                         abs_error=float(err), tolerance=tol, passed=bool(ok), note=note))
    return ok


# ------------------------------------------------------------------ R1: the circle mode, spectral route
def spectral_deriv(f_samples, period, order=1):
    N = len(f_samples)
    k = np.fft.fftfreq(N, d=period / N) * 2 * np.pi
    F = np.fft.fft(f_samples)
    return np.real(np.fft.ifft((1j * k) ** order * F))


xg, wg = np.polynomial.legendre.leggauss(96)
thg = np.pi * (xg + 1.0)          # Gauss-Legendre nodes on [0, 2pi]
wth = np.pi * wg                  # weights; (1/2pi) * sum w f = mean


def gl_mean(f):
    return float(np.sum(wth * f) / (2 * np.pi))


preps = [
    dict(kappa=1.3, nu=0.8, A=0.9, n=1, delta=0.3, th0=1.1),
    dict(kappa=2.7, nu=1.9, A=0.35, n=4, delta=-2.0, th0=0.2),
    dict(kappa=0.5, nu=0.45, A=2.2, n=7, delta=1.4, th0=-1.3),
]
for i, p in enumerate(preps):
    w = p["n"] * p["nu"]
    Eexp = p["kappa"] * p["A"] ** 2 * p["n"] ** 2 * p["nu"] ** 2 / 2
    Ntau, Nth = 64, 64
    taus = np.arange(Ntau) * (2 * np.pi / w) / Ntau
    ths = np.arange(Nth) * 2 * np.pi / Nth
    TT, TH = np.meshgrid(taus, ths, indexing="ij")
    U = p["A"] * math.sqrt(2) * np.cos(p["n"] * (TH - p["th0"])) * np.cos(w * TT + p["delta"])
    Ut = np.apply_along_axis(spectral_deriv, 0, U, 2 * np.pi / w, 1)
    Utt = np.apply_along_axis(spectral_deriv, 0, U, 2 * np.pi / w, 2)
    Uth = np.apply_along_axis(spectral_deriv, 1, U, 2 * np.pi, 1)
    Uthth = np.apply_along_axis(spectral_deriv, 1, U, 2 * np.pi, 2)
    E_tau = p["kappa"] / 2 * np.mean(Ut ** 2 + p["nu"] ** 2 * Uth ** 2, axis=1)
    rec("R1", f"energy at 64 own-clock readings, prep{i} (max dev)", float(np.max(np.abs(E_tau - Eexp))), 0.0,
        1e-12 * max(1, Eexp), "spectral derivatives; kappa A^2 n^2 nu^2/2 at every tau")
    rec("R1", f"free equation residual prep{i}", float(np.max(np.abs(Utt - p["nu"] ** 2 * Uthth))), 0.0,
        1e-9 * max(1, w ** 2), "u_tautau - nu^2 u_thetatheta, spectral")
    rec("R1", f"mean of u prep{i}", float(np.max(np.abs(np.mean(U, axis=1)))), 0.0, 1e-13, "IP4")
    rec("R1", f"mean of u_tau prep{i}", float(np.max(np.abs(np.mean(Ut, axis=1)))), 0.0, 1e-11, "IP4")
    # Gauss-Legendre at one irrational own-clock reading with closed-form derivatives of the sampled formula
    tau = 0.7310585
    D = w * tau + p["delta"]
    ut = -p["A"] * math.sqrt(2) * np.cos(p["n"] * (thg - p["th0"])) * w * math.sin(D)
    uth = -p["A"] * math.sqrt(2) * p["n"] * np.sin(p["n"] * (thg - p["th0"])) * math.cos(D)
    rec("R1", f"energy by Gauss-Legendre prep{i}", p["kappa"] / 2 * gl_mean(ut ** 2 + p["nu"] ** 2 * uth ** 2), Eexp,
        1e-12 * max(1, Eexp), "96-node Gauss-Legendre on [0, 2pi]")
    # cycle action (1/2pi) int p dz over one cycle, Gauss-Legendre in D
    Dn = np.pi * (xg + 1.0)
    J = float(np.sum(np.pi * wg * (p["kappa"] * p["A"] ** 2 * w * np.sin(Dn) ** 2)) / (2 * np.pi))
    rec("R1", f"cycle action J = E/(n nu) prep{i}", J, Eexp / w, 1e-12, "(N2)")


# ------------------------------------------------------------------ R2: coupled action at fixed lab data, complex step
def kc(V, C):
    return np.sqrt(1 - V ** 2 / C ** 2 + 0j)


C = 2.3
hcs = 1e-30
for i, p in enumerate(preps):
    Eexp = p["kappa"] * p["A"] ** 2 * p["n"] ** 2 * p["nu"] ** 2 / 2
    w = p["n"] * p["nu"]
    for V in (0.0, 0.31 * C, 3 * C / 5, -0.88 * C):
        k = math.sqrt(1 - V ** 2 / C ** 2)
        tau = 2.17
        D = w * tau + p["delta"]
        ut_own = -p["A"] * math.sqrt(2) * np.cos(p["n"] * (thg - p["th0"])) * w * math.sin(D)
        uth = -p["A"] * math.sqrt(2) * p["n"] * np.sin(p["n"] * (thg - p["th0"])) * math.cos(D)
        T = gl_mean((k * ut_own) ** 2)
        G = gl_mean(uth ** 2)

        def L(Vp):
            kk = kc(Vp, C)
            return p["kappa"] / 2 * (T / kk - kk * p["nu"] ** 2 * G)

        P = float(np.imag(L(V + 1j * hcs)) / hcs)
        H = P * V + p["kappa"] * T / k - float(np.real(L(V)))
        rec("R2", f"P from dL/dV at fixed lab data prep{i} V/C={V / C:.2f}", P, Eexp * V / (C ** 2 * k),
            1e-12 * max(1, Eexp), "complex step")
        rec("R2", f"H by Legendre prep{i} V/C={V / C:.2f}", H, Eexp / k, 1e-12 * max(1, Eexp / k), "H = E/k")
        rec("R2", f"H^2 - C^2 P^2 prep{i} V/C={V / C:.2f}", H ** 2 - C ** 2 * P ** 2, Eexp ** 2,
            1e-11 * max(1, Eexp ** 2), "= E^2")
        rec("R2", f"H - P V prep{i} V/C={V / C:.2f}", H - P * V, k * Eexp, 1e-12 * max(1, Eexp), "= k E")


# ------------------------------------------------------------------ R3: hyper-dual Hessian of -E k(W)
class HD:
    """Hyper-dual number a + b e1 + c e2 + d e1 e2 (e1^2 = e2^2 = 0)."""

    def __init__(self, a, b=0.0, c=0.0, d=0.0):
        self.a, self.b, self.c, self.d = a, b, c, d

    def __add__(self, o):
        o = o if isinstance(o, HD) else HD(o)
        return HD(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    __radd__ = __add__

    def __neg__(self):
        return HD(-self.a, -self.b, -self.c, -self.d)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, HD) else HD(o)))

    def __rsub__(self, o):
        return HD(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, HD) else HD(o)
        return HD(self.a * o.a, self.a * o.b + self.b * o.a, self.a * o.c + self.c * o.a,
                  self.a * o.d + self.b * o.c + self.c * o.b + self.d * o.a)

    __rmul__ = __mul__

    def sqrt(self):
        f0 = math.sqrt(self.a)
        f1 = 0.5 / f0
        f2 = -0.25 / (self.a * f0)
        return HD(f0, f1 * self.b, f1 * self.c, f1 * self.d + f2 * self.b * self.c)


def own_clock_term(Wc, E, C):
    s = HD(0.0)
    for x in Wc:
        s = s + x * x
    return -E * (1 - s * (1.0 / C ** 2)).sqrt()


E = 1.37
for Wv in (np.array([0.0, 0.0, 0.0]), np.array([0.6, 0.0, 0.0]) * C, np.array([0.21, -0.48, 0.33]) * C):
    Hm = np.zeros((3, 3))
    grad = np.zeros(3)
    for a in range(3):
        for b in range(3):
            Wc = [HD(Wv[j], 1.0 if j == a else 0.0, 1.0 if j == b else 0.0, 0.0) for j in range(3)]
            r = own_clock_term(Wc, E, C)
            Hm[a, b] = r.d
            if a == b:
                grad[a] = r.b
    k = math.sqrt(1 - float(Wv @ Wv) / C ** 2)
    rec("R3", f"gradient P = E V/(C^2 k) at W/C={np.round(Wv / C, 2).tolist()}", float(np.max(np.abs(grad - E * Wv / (C ** 2 * k)))), 0.0, 1e-14)
    Jexp = E / (C ** 2 * k) * np.eye(3) + E / (C ** 4 * k ** 3) * np.outer(Wv, Wv)
    rec("R3", f"tensor dP_i/dV_j at W/C={np.round(Wv / C, 2).tolist()}", float(np.max(np.abs(Hm - Jexp))), 0.0, 1e-13,
        "(E/(C^2 k)) delta + (E/(C^4 k^3)) V V")
    if float(Wv @ Wv) > 0:
        nV = Wv / np.linalg.norm(Wv)
        perp = np.cross(nV, np.array([0.3, 0.9, -0.2]))
        perp /= np.linalg.norm(perp)
        rec("R3", f"along the motion at W/C={np.round(Wv / C, 2).tolist()}", float(nV @ Hm @ nV), E / (C ** 2 * k ** 3), 1e-13)
        rec("R3", f"across the motion at W/C={np.round(Wv / C, 2).tolist()}", float(perp @ Hm @ perp), E / (C ** 2 * k), 1e-13)
    else:
        rec("R3", "rest coefficient E/C^2 (diagonal)", float(np.max(np.abs(Hm - E / C ** 2 * np.eye(3)))), 0.0, 1e-15)
# collinear-work route: H = E/k(V); dH/dV by complex step; dP/dV = (dH/dV)/V
for V in (0.17 * C, 3 * C / 5, 0.93 * C):
    dH = float(np.imag(E / kc(V + 1j * hcs, C)) / hcs)
    k = math.sqrt(1 - V ** 2 / C ** 2)
    rec("R3", f"collinear work dP/dV = (dH/dV)/V at V/C={V / C:.2f}", dH / V, E / (C ** 2 * k ** 3), 1e-12,
        "dH = V dP with H = E/k")

# ------------------------------------------------------------------ R4: V = 3C/5 by rapidity, exact
ch, sh = Fr(5, 4), Fr(3, 4)                     # tanh phi = 3/5
assert ch * ch - sh * sh == 1 and sh / ch == Fr(3, 5)
Ex, Cx = Fr(11, 7), Fr(13, 5)
Vx = Cx * sh / ch
k = 1 / ch
rec("R4", "k at 3C/5", k, Fr(4, 5))
rec("R4", "H = E cosh phi", Ex * ch, 5 * Ex / 4)
rec("R4", "P = (E/C) sinh phi", Ex * sh / Cx, 3 * Ex / (4 * Cx))
rec("R4", "H - P V = E/cosh phi", Ex * ch - (Ex * sh / Cx) * Vx, 4 * Ex / 5)
rec("R4", "H^2 - C^2 P^2", (Ex * ch) ** 2 - Cx ** 2 * (Ex * sh / Cx) ** 2, Ex ** 2)
# dP/dV = (E/C) cosh phi dphi/dV, dphi/dV = cosh^2 phi / C
rec("R4", "dP/dV along = E cosh^3 phi / C^2", Ex * ch ** 3 / Cx ** 2, 125 * Ex / (64 * Cx ** 2))
rec("R4", "dP/dV across = E cosh phi / C^2", Ex * ch / Cx ** 2, 5 * Ex / (4 * Cx ** 2))
rec("R4", "at rest: P, H, dP/dV", (Fr(0), Ex, Ex / Cx ** 2), (Ex * 0 / Cx, Ex * 1, Ex * 1 ** 3 / Cx ** 2))

# ------------------------------------------------------------------ R5: impulse relation, rapidity
for chv, shv in ((Fr(5, 4), Fr(3, 4)), (Fr(13, 12), Fr(5, 12)), (Fr(17, 8), Fr(15, 8))):
    W = Ex * (chv - 1)
    Ic = Ex * shv                              # C I
    rec("R5", f"2EW + W^2 - C^2 I^2 at cosh={chv}", 2 * Ex * W + W ** 2 - Ic ** 2, Fr(0))
    rec("R5", f"inverse E = (C^2 I^2 - W^2)/(2W) at cosh={chv}", (Ic ** 2 - W ** 2) / (2 * W), Ex)
rec("R5", "I-in IP6 example W = 1, |I| = sqrt 3, C = 1", (Fr(3) - 1) / (2 * 1), Fr(1))

# ------------------------------------------------------------------ R6: nullity of the total map
for n in range(1, 13):
    M = np.ones((1, n))
    s = np.linalg.svd(M, compute_uv=False)
    rank = int(np.sum(s > 1e-12))
    rec("R6", f"dim ker(total) for n={n}", n - rank, n - 1, 0, "SVD")

# ------------------------------------------------------------------ R7: two trial centre expressions
E1, E2 = 3.0, 2.0
for V, t1, t2 in ((0.0, 5.0, 5.0), (0.9, 6.3663088257, 5.0)):
    Cc = 1.0
    R1 = lambda Vp: -kc(Vp, Cc) * E1 - E2
    R2 = lambda Vp: -kc(Vp, Cc) * (E1 + E2)
    out = []
    for R in (R1, R2):
        P = float(np.imag(R(V + 1j * hcs)) / hcs)      # L = R, P = dL/dV
        H = V * P - float(np.real(R(V)))
        out.append(math.sqrt(H * H - Cc ** 2 * P * P))
    rec("R7", f"R1 invariant at V={V}C", out[0], t1, 5e-11, "printed 6.3663088257 (10 decimals)")
    rec("R7", f"R2 invariant at V={V}C", out[1], t2, 1e-12)
    k = math.sqrt(1 - V ** 2)
    rec("R7", f"R1 closed form E1^2 + 2E1E2/k + E2^2 at V={V}C", out[0] ** 2, E1 ** 2 + 2 * E1 * E2 / k + E2 ** 2, 1e-11)

# ------------------------------------------------------------------ R8: readings with one store off the clock (R1)
Cc, E1, E2 = 1.0, 3.0, 2.0
for V in (0.3, 0.75):
    k = math.sqrt(1 - V ** 2)
    P = E1 * V / (Cc ** 2 * k)
    H = E1 / k + E2
    rec("R8", f"momentum inverse C^2 k P / V at V={V}", Cc ** 2 * k * P / V, E1, 1e-12, "reads the carried E1")
    rec("R8", f"energy inverse k H at V={V} (reads E1 + k E2, not E1)", k * H, E1 + k * E2, 1e-12,
        "H inverse reads the carried total only when no off-clock store enters H")
    rec("R8", f"k H differs from the carried total at V={V}", float(abs(k * H - E1) > 1e-6), 1.0, 0.0)
    W = H - (E1 + E2)                       # H(V) - H(0); the off-clock store cancels
    rec("R8", f"impulse pair reads E1 at V={V}", (Cc ** 2 * P ** 2 - W ** 2) / (2 * W), E1, 1e-12)
hh = 1e-30
coef = float(np.imag(E1 * (0 + 1j * hh) / kc(0 + 1j * hh, 1.0)) / hh)
rec("R8", "rest coefficient reads E1/C^2 with the off-clock store present", coef, E1, 1e-15)

# ------------------------------------------------------------------ R9: own-clock derivative, general L0
for name, L0, dL0 in (
    ("L0 = -m sqrt(1 - w^2)", lambda w: -1.7 * np.sqrt(1 - w * w), lambda w: 1.7 * w / np.sqrt(1 - w * w)),
    ("L0 = cos(w) - U", lambda w: np.cos(w) - 0.4, lambda w: -np.sin(w)),
):
    for yd, kk in ((0.35, 0.8), (-0.2, 1.6)):
        d = float(np.imag((kk + 1j * hcs) * L0(yd / (kk + 1j * hcs))) / hcs)
        w = yd / kk
        rec("R9", f"{name}, ydot={yd}, k={kk}", d, L0(w) - dL0(w) * w, 1e-13, "(V1)")
# two-component velocity, L0(w) = (m/2)|w|^2 - U + b . w
m, U, b = 1.3, 0.6, np.array([0.2, -0.5])
ydv, kk = np.array([0.4, 0.9]), 0.7
f = lambda q: q * (m / 2 * np.sum((ydv / q) ** 2) - U + np.sum(b * ydv / q))
d = float(np.imag(f(kk + 1j * hcs)) / hcs)
w = ydv / kk
rec("R9", "two-component velocity", d, (m / 2 * w @ w - U + b @ w) - (m * w + b) @ w, 1e-13,
    "(V1) holds for a vector velocity; the module's Lemma.own_clock_deriv states a scalar one")

# ------------------------------------------------------------------ R10: fixed-momentum mixed response (I-in V1)
# Two carried stores, H(E_I, E_s; P) = sqrt((E_I + E_s)^2 + C^2 P^2); q = E0/H at fixed P.
Cc, P0, EI, Es, ws = 1.0, 2.1, 3.0, 2.0, 1.7
Hf = lambda a, b: np.sqrt((a + b) ** 2 + Cc ** 2 * P0 ** 2 + 0j)
h = 1e-30
dH_dEI = float(np.imag(Hf(EI + 1j * h, Es)) / h)
H0 = float(np.real(Hf(EI, Es)))
rec("R10", "dH/dE_I at fixed P = q", dH_dEI, (EI + Es) / H0, 1e-14)
# mixed second derivative: complex step in E_s of the analytic dH/dE_I = (E_I + E_s)/H
dHI = lambda b: (EI + b) / Hf(EI, b)
mixed = float(np.imag(dHI(Es + 1j * h)) / h)
rec("R10", "d2H/dE_I dE_s at fixed P = C^2 P^2/H^3", mixed, Cc ** 2 * P0 ** 2 / H0 ** 3, 1e-14)
qf = lambda a: (a + Es) / Hf(a, Es)
spect = float(np.imag(ws * qf(EI + 1j * h)) / h)
rec("R10", "spectator lab rate d(q w_s)/dE_I at fixed P = w_s C^2 P^2/H^3", spect, ws * Cc ** 2 * P0 ** 2 / H0 ** 3, 1e-14,
    "change one carried store, read another store's laboratory phase rate; a different experiment from R1 vs R2")

passed = sum(r["passed"] for r in rows)
OUT.write_text(json.dumps(dict(checks=len(rows), passed=passed, results=rows), indent=1), encoding="utf-8")
print(passed, "of", len(rows))
for r in rows:
    if not r["passed"]:
        print("FAIL", r)
