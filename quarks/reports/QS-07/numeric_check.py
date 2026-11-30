"""Independent numerical and exact checks of the QS-07 inertia results (Quarks.Up.Inertia).

Routes independent of the Lean proofs:
  * the circle mode sampled on a grid, with derivatives by centred finite differences of the sampled wave
    (never the closed-form derivative), and integrals over the circle by the periodic trapezoid rule;
  * the centre momentum by a centred finite difference, in the centre velocity, of the coupled action
    L(V') = (kappa/2) * int (u_t^2 / k(V') - k(V') nu^2 u_theta^2) dmu evaluated at FIXED laboratory data of the
    circle mode carried at V (I-in.md (G3): vary at fixed u, u_t before inserting the solved wave), and the
    centre energy by the Legendre transform of that action with the finite-difference momentum;
  * the readings of stores on and off the centre clock from the centre action itself (P by a difference, H by
    the Legendre transform), with the inverses tested against an off-clock store (review R3, R9);
  * the laboratory rate of the mode by a discrete Fourier transform of the sampled laboratory history;
  * the fixed-momentum mixed response and the coherent cross term by differences and quadrature;
  * the carried-energy coefficient by finite differences of P at fixed carried total, in one and three dimensions;
  * exact rational arithmetic (fractions.Fraction) for the V = 3C/5 test, where k = 4/5, and for the rank of the
    redistributions;
  * the two trial centre expressions of I-in.md at 0.9C against the printed 6.3663088257 and 5.
Units: declared model units (kappa, nu, A, C dimensionless numbers); no laboratory unit is used.
Run: python -I -B quarks/reports/QS-07/numeric_check.py  (writes numeric.json beside this file)
"""

from fractions import Fraction as F
import json
import math
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
OUT = HERE / "numeric.json"
checks = []


def record(name, value, expected, tol, note="", kind="independent"):
    err = abs(value - expected)
    ok = bool(err <= tol)
    checks.append(dict(name=name, value=float(value), expected=float(expected), abs_error=float(err),
                       tolerance=float(tol), passed=ok, note=note, kind=kind))
    return ok


def record_exact(name, value, expected, note="", kind="exact arithmetic"):
    ok = value == expected
    checks.append(dict(name=name, value=str(value), expected=str(expected), passed=bool(ok), note=note, kind=kind))
    return ok


# ---------------------------------------------------------------- the circle mode, sampled
def u(A, nu, delta, th0, n, tau, theta):
    return A * math.sqrt(2) * np.cos(n * (theta - th0)) * np.cos(n * nu * tau + delta)


def mode_energy(kappa, A, nu, n):
    return kappa * A ** 2 * n ** 2 * nu ** 2 / 2


def circle_mean(values):
    """Periodic trapezoid rule for (1/2pi) int_0^{2pi} f dtheta on a uniform grid (endpoint excluded)."""
    return float(np.mean(values))


def fd_tau(A, nu, delta, th0, n, tau, theta, h):
    return (u(A, nu, delta, th0, n, tau + h, theta) - u(A, nu, delta, th0, n, tau - h, theta)) / (2 * h)


def fd_theta(A, nu, delta, th0, n, tau, theta, h):
    return (u(A, nu, delta, th0, n, tau, theta + h) - u(A, nu, delta, th0, n, tau, theta - h)) / (2 * h)


preps = [
    dict(kappa=2.0, nu=1.0, A=1.0, n=1, delta=0.0, th0=0.0),
    dict(kappa=0.7, nu=1.3, A=0.45, n=2, delta=0.9, th0=0.4),
    dict(kappa=3.1, nu=0.6, A=1.7, n=3, delta=-1.2, th0=2.0),
    dict(kappa=1.0, nu=2.2, A=0.2, n=5, delta=2.5, th0=-0.7),
]
taus = [0.0, 0.37, 1.9, 5.2]

for N in (64, 256):
    theta = np.linspace(0, 2 * np.pi, N, endpoint=False)
    for i, p in enumerate(preps):
        for tau in taus:
            h = 1e-5
            ut = fd_tau(p["A"], p["nu"], p["delta"], p["th0"], p["n"], tau, theta, h)
            uth = fd_theta(p["A"], p["nu"], p["delta"], p["th0"], p["n"], tau, theta, h)
            E = p["kappa"] / 2 * circle_mean(ut ** 2 + p["nu"] ** 2 * uth ** 2)
            Eexp = mode_energy(p["kappa"], p["A"], p["nu"], p["n"])
            record(f"wave_energy prep{i} tau={tau} N={N}", E, Eexp, 1e-8 * max(1, Eexp),
                   "energy by quadrature of finite-difference derivatives = kappa A^2 n^2 nu^2/2")
            mean_u = circle_mean(u(p["A"], p["nu"], p["delta"], p["th0"], p["n"], tau, theta))
            record(f"wave_mean_zero u prep{i} tau={tau} N={N}", mean_u, 0.0, 1e-12, "IP4 domain")
            record(f"wave_mean_zero u_tau prep{i} tau={tau} N={N}", circle_mean(ut), 0.0, 1e-9, "IP4 domain")
            kin = circle_mean(ut ** 2)
            pot = circle_mean(uth ** 2)
            D = p["n"] * p["nu"] * tau + p["delta"]
            # centred-difference bound for a squared derivative: truncation (2/3) A^2 w^4 h^2 plus rounding
            # 2 |u'| eps |u|/h with |u| <= A sqrt 2, |u'| <= A sqrt 2 w; w the rate, eps the double epsilon
            eps = np.finfo(float).eps
            tk = 2 / 3 * p["A"] ** 2 * (p["n"] * p["nu"]) ** 4 * h ** 2 + 4 * eps * p["A"] ** 2 * p["n"] * p["nu"] / h
            tp = 2 / 3 * p["A"] ** 2 * p["n"] ** 4 * h ** 2 + 4 * eps * p["A"] ** 2 * p["n"] / h
            record(f"wave_quadratures kin prep{i} tau={tau} N={N}", kin,
                   p["A"] ** 2 * p["n"] ** 2 * p["nu"] ** 2 * math.sin(D) ** 2, tk,
                   "int u_tau^2 dmu; tolerance = centred-difference truncation bound")
            record(f"wave_quadratures pot prep{i} tau={tau} N={N}", pot,
                   p["A"] ** 2 * p["n"] ** 2 * math.cos(D) ** 2, tp,
                   "int u_theta^2 dmu; tolerance = centred-difference truncation bound")

# free equation by second differences at random points
rng = np.random.default_rng(7)
for i, p in enumerate(preps):
    worst = 0.0
    for _ in range(50):
        tau, th = rng.uniform(-3, 3), rng.uniform(0, 2 * np.pi)
        h = 1e-3
        f = lambda t, x: u(p["A"], p["nu"], p["delta"], p["th0"], p["n"], t, x)
        utt = (f(tau + h, th) - 2 * f(tau, th) + f(tau - h, th)) / h ** 2
        uxx = (f(tau, th + h) - 2 * f(tau, th) + f(tau, th - h)) / h ** 2
        worst = max(worst, abs(utt - p["nu"] ** 2 * uxx))
    record(f"wave_equation residual prep{i}", worst, 0.0, 1e-4 * max(1, p["n"] ** 2 * p["nu"] ** 2),
           "max |u_tautau - nu^2 u_thetatheta| over 50 random points, second differences h = 1e-3")
    worst = max(abs(u(p["A"], p["nu"], p["delta"], p["th0"], p["n"], t, x + 2 * np.pi)
                    - u(p["A"], p["nu"], p["delta"], p["th0"], p["n"], t, x))
                for t, x in rng.uniform(-3, 3, size=(20, 2)))
    record(f"wave_periodic prep{i}", worst, 0.0, 1e-12, "return after one turn")

# cycle action J = E/(n nu) by quadrature of p dz over one cycle
for i, p in enumerate(preps):
    Dg = np.linspace(0, 2 * np.pi, 4096, endpoint=False)
    w = p["n"] * p["nu"]
    integrand = (-(p["kappa"] * p["A"] * w * np.sin(Dg))) * (-(p["A"] * np.sin(Dg)))
    J = float(np.mean(integrand))
    record(f"wave_action prep{i}", J, mode_energy(p["kappa"], p["A"], p["nu"], p["n"]) / w, 1e-12,
           "(1/2pi) contour integral p dz = E/(n nu)")
    # averaged unvaried Lagrangian of the solved mode
    Lavg = float(np.mean(p["kappa"] / 2 * (p["A"] ** 2 * p["n"] ** 2 * p["nu"] ** 2 * np.sin(Dg) ** 2
                                          - p["nu"] ** 2 * p["A"] ** 2 * p["n"] ** 2 * np.cos(Dg) ** 2)))
    record(f"averaged_lagrangian_zero prep{i}", Lavg, 0.0, 1e-12, "cycle average of L_* on the solved mode")

# amplitude for an energy, on the wave
for E in (0.3, 1.0, 7.5):
    for i, p in enumerate(preps):
        A = math.sqrt(2 * E / p["kappa"]) / (p["n"] * p["nu"])
        theta = np.linspace(0, 2 * np.pi, 128, endpoint=False)
        ut = fd_tau(A, p["nu"], p["delta"], p["th0"], p["n"], 0.81, theta, 1e-5)
        uth = fd_theta(A, p["nu"], p["delta"], p["th0"], p["n"], 0.81, theta, 1e-5)
        Eq = p["kappa"] / 2 * circle_mean(ut ** 2 + p["nu"] ** 2 * uth ** 2)
        record(f"standing_wave_on_wave E={E} prep{i}", Eq, E, 1e-8 * max(1, E), "A = sqrt(2E/kappa)/(n nu)")


# ---------------------------------------------------------------- the centre: coupled action at fixed lab data
def clock(V, C):
    return math.sqrt(1 - V ** 2 / C ** 2)


def coupled_L(Vp, C, kappa, nu, T, G):
    k = clock(Vp, C)
    return kappa / 2 * (T / k - k * nu ** 2 * G)


C = 1.7
theta = np.linspace(0, 2 * np.pi, 256, endpoint=False)
for i, p in enumerate(preps):
    Eexp = mode_energy(p["kappa"], p["A"], p["nu"], p["n"])
    for V in (0.0, 3 * C / 5, -0.4 * C, 0.95 * C):
        k = clock(V, C)
        tau = 1.234
        ut_own = fd_tau(p["A"], p["nu"], p["delta"], p["th0"], p["n"], tau, theta, 1e-5)
        uth = fd_theta(p["A"], p["nu"], p["delta"], p["th0"], p["n"], tau, theta, 1e-5)
        T = circle_mean((k * ut_own) ** 2)          # laboratory data: u_t = k u_tau
        G = circle_mean(uth ** 2)
        h = 1e-6 * C
        P_fd = (coupled_L(V + h, C, p["kappa"], p["nu"], T, G) - coupled_L(V - h, C, p["kappa"], p["nu"], T, G)) / (2 * h)
        P_exp = Eexp * V / (C ** 2 * k)
        record(f"centre momentum from the coupled action prep{i} V/C={V / C:.3f}", P_fd, P_exp,
               1e-6 * max(1, abs(P_exp)), "dL/dV at fixed laboratory data of the mode = E V/(C^2 k)")
        # Legendre transform with the finite-difference momentum: H = P V + (kappa T/k - L)
        H = P_fd * V + (p["kappa"] * T / k - coupled_L(V, C, p["kappa"], p["nu"], T, G))
        record(f"centre energy H prep{i} V/C={V / C:.3f}", H, Eexp / k, 1e-6 * max(1, Eexp / k),
               "H = E/k (Legendre transform of the action with P from the finite difference)")
        record(f"invariant prep{i} V/C={V / C:.3f}", H ** 2 - C ** 2 * P_fd ** 2, Eexp ** 2,
               1e-6 * max(1, Eexp ** 2), "H^2 - C^2 P^2 = E^2 (both from the action)")
        record(f"Legendre term prep{i} V/C={V / C:.3f}", H - P_fd * V, k * Eexp, 1e-6 * max(1, Eexp),
               "H - PV = kE (from the action)")
        w = p["n"] * p["nu"]
        record(f"action reading prep{i} V/C={V / C:.3f}", (H - P_fd * V) / (k * w), Eexp / w, 1e-6 * max(1, Eexp / w),
               "(H - PV)/(k n nu) = E/(n nu), the same at every V (from the action)")


def P_of(E, V, C):
    return E * V / (C ** 2 * clock(V, C))


# carried-energy coefficient at fixed carried total
for E in (1.0, 2.5):
    for V in (0.0, 3 * C / 5, 0.8 * C):
        h = 1e-6 * C
        dP = (P_of(E, V + h, C) - P_of(E, V - h, C)) / (2 * h)
        record(f"momentum_deriv E={E} V/C={V / C:.2f}", dP, E / (C ** 2 * clock(V, C) ** 3), 1e-6,
               "dP/dV = E/(C^2 k^3); E/C^2 at rest")


# three dimensions: Jacobian of P(W) = E W/(C^2 k(W)) at W = (3C/5, 0, 0) by finite differences
def P3(E, W, C):
    k = math.sqrt(1 - float(np.dot(W, W)) / C ** 2)
    return E * W / (C ** 2 * k)


E = 1.9
for Wv in (np.array([3 * C / 5, 0.0, 0.0]), np.array([0.3, -0.5, 0.2]) * C, np.zeros(3)):
    Jm = np.zeros((3, 3))
    for j in range(3):
        e = np.zeros(3)
        e[j] = 1e-6
        Jm[:, j] = (P3(E, Wv + e, C) - P3(E, Wv - e, C)) / 2e-6
    k = math.sqrt(1 - float(np.dot(Wv, Wv)) / C ** 2)
    Jexp = E / (C ** 2 * k) * np.eye(3) + E / (C ** 4 * k ** 3) * np.outer(Wv, Wv)
    record(f"finite_speed_tensor W/C={np.round(Wv / C, 3).tolist()}", float(np.max(np.abs(Jm - Jexp))), 0.0, 1e-6,
           "dP_i/dV_j = (E/(C^2 k)) delta_ij + (E/(C^4 k^3)) V_i V_j")
    if np.dot(Wv, Wv) > 0:
        long = Jm @ (Wv / np.linalg.norm(Wv))
        record(f"longitudinal W/C={np.round(Wv / C, 3).tolist()}", float(np.dot(long, Wv / np.linalg.norm(Wv))),
               E / (C ** 2 * k ** 3), 1e-6, "E/(C^2 k^3) along the motion")
        perp = np.cross(Wv, np.array([0.0, 0.0, 1.0]))
        if np.linalg.norm(perp) < 1e-9:
            perp = np.cross(Wv, np.array([0.0, 1.0, 0.0]))
        perp = perp / np.linalg.norm(perp)
        record(f"transverse W/C={np.round(Wv / C, 3).tolist()}", float(np.dot(Jm @ perp, perp)),
               E / (C ** 2 * k), 1e-6, "E/(C^2 k) across the motion")

# ---------------------------------------------------------------- the two speeds, exact
Ex, Cx = F(7, 3), F(17, 10)
Vx = 3 * Cx / 5
k2 = 1 - Vx ** 2 / Cx ** 2
record_exact("two_speeds k^2 at 3C/5", k2, F(16, 25))
kx = F(4, 5)
assert kx * kx == k2
Px = Ex * Vx / (Cx ** 2 * kx)
Hx = Ex / kx
record_exact("two_speeds P at 3C/5", Px, 3 * Ex / (4 * Cx))
record_exact("two_speeds H at 3C/5", Hx, 5 * Ex / 4)
record_exact("two_speeds invariant at 3C/5", Hx ** 2 - Cx ** 2 * Px ** 2, Ex ** 2)
record_exact("two_speeds H - PV at 3C/5", Hx - Px * Vx, 4 * Ex / 5)
record_exact("two_speeds dP/dV at 3C/5", Ex / (Cx ** 2 * kx ** 3), 125 * Ex / (64 * Cx ** 2))
record_exact("two_speeds transverse at 3C/5", Ex / (Cx ** 2 * kx), 5 * Ex / (4 * Cx ** 2))
# at rest, from the own-clock term L(V) = -k(V) E of the same carried total (finite differences of the action)
Er, Cr = 2.3, 1.7
Lterm = lambda V: -clock(V, Cr) * Er
hr = 1e-5
P0 = (Lterm(hr) - Lterm(-hr)) / (2 * hr)
record("two_speeds at rest P from the own-clock term", P0, 0.0, 1e-9, "P(0) = 0, finite difference of -kE")
record("two_speeds at rest H from the own-clock term", P0 * 0 - Lterm(0.0), Er, 1e-12, "H(0) = 0 P - L(0) = E")
d2 = (Lterm(hr) - 2 * Lterm(0.0) + Lterm(-hr)) / hr ** 2
record("two_speeds at rest dP/dV from the own-clock term", d2, Er / Cr ** 2, 1e-5, "second difference of -kE = E/C^2")
# the laboratory rate: the frequency of the sampled laboratory history u(k t) by a discrete Fourier transform
for kk in (1.0, 0.8, 0.6):
    p = preps[1]
    Tw, Ns = 200 * 2 * np.pi, 2 ** 16
    ts = np.linspace(0, Tw, Ns, endpoint=False)
    sig = u(p["A"], p["nu"], p["delta"], p["th0"], p["n"], kk * ts, 0.3)
    spec = np.abs(np.fft.rfft(sig * np.hanning(Ns)))
    freqs = np.fft.rfftfreq(Ns, d=Tw / Ns) * 2 * np.pi
    j = int(np.argmax(spec[1:])) + 1
    # parabolic interpolation of the peak
    a, b, c = np.log(spec[j - 1]), np.log(spec[j]), np.log(spec[j + 1])
    shift = 0.5 * (a - c) / (a - 2 * b + c)
    omega = freqs[j] + shift * (freqs[1] - freqs[0])
    record(f"lab_rate k={kk}", omega, kk * p["n"] * p["nu"], 2e-3,
           "laboratory angular frequency of u(k t) by FFT (Hann window, interpolated peak) = k n nu")

# ---------------------------------------------------------------- one sum, the allocation, the indicators
for n in range(1, 8):
    # kernel of the total map: basis e_i - e_0, i = 1..n-1; exact rank by fraction Gaussian elimination
    rows = [[F(1 if j == i else 0) - F(1 if j == 0 else 0) for j in range(n)] for i in range(1, n)]

    def rank(M):
        M = [r[:] for r in M]
        r = 0
        cols = len(M[0]) if M else 0
        for c in range(cols):
            piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
            if piv is None:
                continue
            M[r], M[piv] = M[piv], M[r]
            for i in range(len(M)):
                if i != r and M[i][c] != 0:
                    f = M[i][c] / M[r][c]
                    M[i] = [a - f * b for a, b in zip(M[i], M[r])]
            r += 1
        return r
    rk = rank(rows) if rows else 0
    assert all(sum(r) == 0 for r in rows)
    # with the total functional appended the rank is n: the kernel has dimension exactly n - 1
    full = rank(rows + [[F(1)] * n])
    record_exact(f"redistributions_rank n={n}", (rk, full), (n - 1, n), "dim ker = n - 1, rank with the total = n")

def centre_from_action(Lfun, V, C, h=1e-6):
    """P = dL/dV by a centred difference and H = P V - L, from a centre action L(V)."""
    P = (Lfun(V + h * C) - Lfun(V - h * C)) / (2 * h * C)
    return P, P * V - Lfun(V)


def store_action(chi, e):
    """The centre action of stores of own energy e_i: -k e_i on the centre clock (chi = 1), -e_i off it."""
    chi, e = np.asarray(chi, float), np.asarray(e, float)
    return lambda V: float(np.sum(chi * (-clock(V, C) * e) + (1 - chi) * (-e)))


for trial in range(5):
    n = int(rng.integers(2, 7))
    e = rng.uniform(-1, 3, size=n)
    dlt = rng.normal(size=n)
    dlt -= dlt.mean()                                  # a redistribution that keeps the total
    e2 = e + dlt
    for V in (0.0, 0.6 * C):
        Pa, Ha = centre_from_action(store_action(np.ones(n), e), V, C)
        Pb, Hb = centre_from_action(store_action(np.ones(n), e2), V, C)
        record(f"allocation_freedom P n={n} trial={trial} V/C={V / C:.1f}", Pb, Pa, 1e-7,
               "two allocations with the same total, P from the action")
        record(f"allocation_freedom H n={n} trial={trial} V/C={V / C:.1f}", Hb, Ha, 1e-7,
               "two allocations with the same total, H from the action")
E0, x = 4.0, 1.3
Pa, Ha = centre_from_action(store_action([1, 0], [E0, x]), 0.6 * C, C)
Pb, Hb = centre_from_action(store_action([1, 1], [E0 - x, x]), 0.6 * C, C)
record("indicator_freedom P", Pa, Pb, 1e-7, "(1,0)(E0,x) and (1,1)(E0-x,x): the same carried total, the same P")
record("indicator_freedom H differs by the off-clock store", Ha - Hb, x, 1e-7,
       "H includes the off-clock store's own energy: H_a - H_b = x (off_clock_store_readings)")

# one reading fixes the sum, and the readings with a store off the centre clock (from the action)
for E1 in (0.5, 3.0):
    for E2 in (0.0, 2.0):
        L = store_action([1, 0], [E1, E2])
        for V in (0.25 * C, -0.7 * C):
            k = clock(V, C)
            P, H = centre_from_action(L, V, C)
            P0, H0 = centre_from_action(L, 0.0, C)
            record(f"inverse from P E1={E1} E2={E2} V/C={V / C}", C ** 2 * k * P / V, E1, 1e-6,
                   "C^2 k P/V reads the carried total E1 with or without the off-clock E2")
            record(f"energy inverse E1={E1} E2={E2} V/C={V / C}", k * H, E1 + k * E2, 1e-6,
                   "k H reads E1 + k E2; the carried total only when E2 = 0")
            W, I = H - H0, P
            record(f"impulse relation E1={E1} E2={E2} V/C={V / C}", 2 * E1 * W + W ** 2 - C ** 2 * I ** 2, 0.0, 1e-5,
                   "2 E1 W + W^2 - C^2 I^2 = 0, W = H(V) - H(0), I = P(V), from the action")
            record(f"impulse inverse E1={E1} E2={E2} V/C={V / C}", (C ** 2 * I ** 2 - W ** 2) / (2 * W), E1, 1e-5,
                   "E1 = (C^2 I^2 - W^2)/(2W)")
        hh = 1e-5
        coef = (L(hh) - 2 * L(0.0) + L(-hh)) / hh ** 2
        record(f"inverse from the rest coefficient E1={E1} E2={E2}", C ** 2 * coef, E1, 1e-4,
               "C^2 d2L/dV2|0 = C^2 dP/dV|0 reads E1")
        P0, H0 = centre_from_action(L, 0.0, C)
        record(f"rest-energy reading E1={E1} E2={E2}", H0, E1 + E2, 1e-9, "H(0) = E1 + E2")

# every centre reading depends on V only through V/C (msg_872)
for _ in range(5):
    E, V, Cc = rng.uniform(0.1, 3), rng.uniform(-0.9, 0.9), rng.uniform(0.3, 4)
    V = V * Cc
    kV = math.sqrt(1 - V ** 2 / Cc ** 2)
    kb = math.sqrt(1 - (V / Cc) ** 2)
    record(f"speed in units of C, momentum C={Cc:.3f}", Cc * E * V / (Cc ** 2 * kV), E * (V / Cc) / kb, 1e-12,
           "C P(E, V, C) = P(E, V/C, 1)")

# the fixed-momentum mixed response: d(q omega)/dE_I = omega C^2 P^2/H^3 at fixed P
for EI, Es, Pm, om in ((3.0, 2.0, 1.1, 0.7), (1.0, 0.5, 0.0, 2.0), (0.4, 2.2, 3.0, 1.3)):
    Cm = 1.7
    qfun = lambda x: (x + Es) / math.sqrt((x + Es) ** 2 + Cm ** 2 * Pm ** 2)
    hh = 1e-6
    dq = (qfun(EI + hh) * om - qfun(EI - hh) * om) / (2 * hh)
    Hm = math.sqrt((EI + Es) ** 2 + Cm ** 2 * Pm ** 2)
    record(f"fixed_momentum_mixed_response P={Pm}", dq, om * Cm ** 2 * Pm ** 2 / Hm ** 3, 1e-8,
           "spectator laboratory phase rate at fixed momentum; zero exactly at P = 0")

# coherent contributions on one circle: cross term by quadrature
theta = np.linspace(0, 2 * np.pi, 512, endpoint=False)
kap, nuc = 1.4, 0.9
for (A1, n1, d1, A2, n2, d2) in ((1.0, 2, 0.0, 0.7, 2, 1.1), (1.0, 1, 0.3, 0.5, 3, 0.2), (0.8, 2, 0.0, 0.8, 2, 0.0)):
    tau = 0.77
    ut1 = fd_tau(A1, nuc, d1, 0.0, n1, tau, theta, 1e-5)
    uh1 = fd_theta(A1, nuc, d1, 0.0, n1, tau, theta, 1e-5)
    ut2 = fd_tau(A2, nuc, d2, 0.0, n2, tau, theta, 1e-5)
    uh2 = fd_theta(A2, nuc, d2, 0.0, n2, tau, theta, 1e-5)
    Eq = lambda a, b: kap / 2 * circle_mean(a ** 2 + nuc ** 2 * b ** 2)
    cross = kap * circle_mean(ut1 * ut2 + nuc ** 2 * uh1 * uh2)
    record(f"coherent_cross_term n1={n1} n2={n2}", Eq(ut1 + ut2, uh1 + uh2), Eq(ut1, uh1) + Eq(ut2, uh2) + cross,
           1e-10, "E[u + w] = E[u] + E[w] + kappa int(u_tau w_tau + nu^2 u_theta w_theta)")
    if n1 != n2:
        record(f"coherent_cross_term distinct degrees n1={n1} n2={n2}", cross, 0.0, 1e-8,
               "distinct degrees: the cross term vanishes")
record("coherent_equal_opposite equal", Eq(2 * ut1, 2 * uh1), 4 * Eq(ut1, uh1), 1e-10, "E[2u] = 4E[u]")
record("coherent_equal_opposite opposite", Eq(ut1 - ut1, uh1 - uh1), 0.0, 1e-15, "E[u - u] = 0",
       kind="restatement (cannot fail: the data are identically zero)")

# the two trial centre expressions (I-in.md, Which stores move with a centre)
EI, EF = 3.0, 2.0
for V, inv1, inv2 in ((0.0, 5.0, 5.0), (0.9, 6.3663088257, 5.0)):
    k = clock(V, 1.0)
    H1, P1 = EI / k + EF, EI * V / k
    H2, P2 = (EI + EF) / k, (EI + EF) * V / k
    record(f"mixed_response R1 at V={V}C", math.sqrt(H1 ** 2 - P1 ** 2), inv1, 5e-11, "one store on the clock, one off")
    record(f"mixed_response R2 at V={V}C", math.sqrt(H2 ** 2 - P2 ** 2), inv2, 1e-12, "both on the clock")
    record(f"mixed_response closed form at V={V}C", H1 ** 2 - P1 ** 2, EI ** 2 + 2 * EI * EF / k + EF ** 2, 1e-10,
           "E1^2 + 2 E1 E2/k + E2^2")

# carried stores add once each: multi-store own-clock action, numerical derivative in k and in V
m = rng.uniform(0.5, 2.0, size=4)
U = rng.uniform(-1, 1, size=4)
ydot = rng.uniform(-1, 1, size=4)
chi = np.array([1.0, 0.0, 1.0, 1.0])
Llab = rng.uniform(-1, 1, size=4)


def Lcentre(k):
    w = ydot / k
    return float(np.sum(chi * k * (m / 2 * w ** 2 - U) + (1 - chi) * Llab))


for V in (0.3 * C, 0.0):
    k = clock(V, C)
    w = ydot / k
    Eown = m / 2 * w ** 2 + U                      # Legendre energy m w^2 - (m/2 w^2 - U)
    h = 1e-6
    dk = (Lcentre(k + h) - Lcentre(k - h)) / (2 * h)
    record(f"carried_stores_deriv V/C={V / C}", dk, -float(np.sum(chi * Eown)), 1e-6, "dL/dk = -sum chi_i E_i")
    hv = 1e-6 * C
    dV = (Lcentre(clock(V + hv, C)) - Lcentre(clock(V - hv, C))) / (2 * hv)
    record(f"carried_centre_momentum V/C={V / C}", dV, float(np.sum(chi * Eown)) * V / (C ** 2 * k), 1e-5,
           "dL/dV = (sum chi E) V/(C^2 k) at fixed laboratory velocities")

# own-clock goal: k L0(ydot/k), L0 = m/2 w^2 - U, derivative -(m/2 (ydot/k)^2 + U)
for mm, UU, yd, kk in ((1.3, 0.4, 0.7, 0.8), (2.0, -1.1, -0.3, 1.7)):
    f = lambda q: q * (mm / 2 * (yd / q) ** 2 - UU)
    d = (f(kk + 1e-6) - f(kk - 1e-6)) / 2e-6
    record(f"own_clock m={mm} U={UU}", d, -(mm / 2 * (yd / kk) ** 2 + UU), 1e-8, "partial_k L = -E0")

passed = sum(1 for c in checks if c["passed"])
kinds = {}
for c in checks:
    kinds[c["kind"]] = kinds.get(c["kind"], 0) + 1
summary = dict(unit="QS-07", script="quarks/reports/QS-07/numeric_check.py", edition="2, after the review (R9)",
               checks=len(checks), passed=passed, all_passed=passed == len(checks), by_kind=kinds,
               resolution="circle grids N = 64, 128, 256 (periodic trapezoid); centred differences h = 1e-5 (wave), "
                          "1e-6 C (centre), second differences h = 1e-3 (free equation)",
               results=checks)
OUT.write_text(json.dumps(summary, indent=1), encoding="utf-8")
print(f"{passed} of {len(checks)} checks pass")
if passed != len(checks):
    for c in checks:
        if not c["passed"]:
            print("FAIL", c)
    raise SystemExit(1)
