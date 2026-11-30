"""Independent recomputation for the QS-06 review (standard library only; run with python -I -B).

Routes differ from the unit's numeric_check.py on purpose:
  * the round unit three-sphere is integrated in hyperspherical coordinates (chi, theta, phi),
    x = (cos chi, sin chi cos theta, sin chi sin theta cos phi, sin chi sin theta sin phi),
    z1 = x1 + i x2, z2 = x3 + i x4, with Gauss-Legendre nodes in chi and theta and a uniform
    periodic grid in phi (the unit uses the Hopf chart with the midpoint rule);
  * every derivative (time, angle, rotation) is a central finite difference of the wave itself,
    never a closed-form derivative;
  * spin components come from the rotation response I Re<Phi_tau, G_n Phi> of the wave on the
    group, with G_n Phi the finite-difference derivative of Phi(g(t)^-1 U); the turns come from a
    Taylor-series matrix exponential of the generator;
  * finite statements (thirds, cancelling phases, return test, rows) use exact Fractions, and the
    measured rows are parsed from Quarks/Core/Evidence.lean, not from observations.json.
"""

import cmath
import json
import math
import re
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]  # .../patterns/quarks
OUT = HERE / "recompute.json"

# ---------------------------------------------------------------- quadrature on S^3


def gauss_legendre(n):
    nodes, weights = [], []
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
        nodes.append(x)
        weights.append(2 / ((1 - x * x) * dp * dp))
    return nodes, weights


def grid(n_chi=28, n_theta=28, n_phi=16):
    xs, ws = gauss_legendre(n_chi)
    ts, vs = gauss_legendre(n_theta)
    pts = []
    for x, w in zip(xs, ws):
        chi = (x + 1) * math.pi / 2
        for t, v in zip(ts, vs):
            th = (t + 1) * math.pi / 2
            for k in range(n_phi):
                ph = 2 * math.pi * k / n_phi
                weight = (w * math.pi / 2) * (v * math.pi / 2) * (2 * math.pi / n_phi)
                weight *= math.sin(chi) ** 2 * math.sin(th) / (2 * math.pi ** 2)
                pts.append((chi, th, ph, weight))
    return pts


def zcoords(chi, th, ph):
    x1 = math.cos(chi)
    x2 = math.sin(chi) * math.cos(th)
    x3 = math.sin(chi) * math.sin(th) * math.cos(ph)
    x4 = math.sin(chi) * math.sin(th) * math.sin(ph)
    return complex(x1, x2), complex(x3, x4)


def grad_sq(f, chi, th, ph, h=1e-5):
    """|grad f|^2 in the round metric d chi^2 + sin^2 chi d theta^2 + sin^2 chi sin^2 theta d phi^2."""
    def val(c, t, p):
        return f(*zcoords(c, t, p))
    dc = (val(chi + h, th, ph) - val(chi - h, th, ph)) / (2 * h)
    dt = (val(chi, th + h, ph) - val(chi, th - h, ph)) / (2 * h)
    dp = (val(chi, th, ph + h) - val(chi, th, ph - h)) / (2 * h)
    s = math.sin(chi)
    return abs(dc) ** 2 + abs(dt) ** 2 / s ** 2 + abs(dp) ** 2 / (s * math.sin(th)) ** 2


def laplacian(f, chi, th, ph, h=1e-4):
    """Laplace-Beltrami operator in the same chart, by nested central differences."""
    def val(c, t, p):
        return f(*zcoords(c, t, p))
    s, st = math.sin, math.sin(th)

    def flux_chi(c):
        return s(c) ** 2 * (val(c + h, th, ph) - val(c - h, th, ph)) / (2 * h)

    def flux_th(t):
        return s(t) * (val(chi, t + h, ph) - val(chi, t - h, ph)) / (2 * h)

    term_c = (flux_chi(chi + h) - flux_chi(chi - h)) / (2 * h) / s(chi) ** 2
    term_t = (flux_th(th + h) - flux_th(th - h)) / (2 * h) / (s(chi) ** 2 * st)
    term_p = (val(chi, th, ph + h) - 2 * val(chi, th, ph) + val(chi, th, ph - h)) / h ** 2
    term_p /= (s(chi) * st) ** 2
    return term_c + term_t + term_p


PTS = grid()

# ---------------------------------------------------------------- SU(2) helpers


def mat_mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def mat_exp(m, terms=80):
    """Taylor series of exp(m) for a 2x2 complex matrix (no closed form used)."""
    result = [[1 + 0j, 0j], [0j, 1 + 0j]]
    term = [[1 + 0j, 0j], [0j, 1 + 0j]]
    for k in range(1, terms):
        term = mat_mul(term, m)
        term = [[x / k for x in row] for row in term]
        result = [[result[i][j] + term[i][j] for j in range(2)] for i in range(2)]
    return result


SIGMA = {
    "x": [[0j, 1 + 0j], [1 + 0j, 0j]],
    "y": [[0j, -1j], [1j, 0j]],
    "z": [[1 + 0j, 0j], [0j, -1 + 0j]],
}


def rotation(axis, t):
    """g(n, t) = exp(-i t n.sigma / 2), I-sp G-turn."""
    return mat_exp([[-0.5j * t * x for x in row] for row in SIGMA[axis]])


def inverse(g):
    # SU(2): inverse is the conjugate transpose
    return [[g[0][0].conjugate(), g[1][0].conjugate()], [g[0][1].conjugate(), g[1][1].conjugate()]]


def act(g, z):
    return (g[0][0] * z[0] + g[0][1] * z[1], g[1][0] * z[0] + g[1][1] * z[1])


def expectation(b, s):
    """b^dagger sigma b / 2, by matrix multiplication."""
    sb = (s[0][0] * b[0] + s[0][1] * b[1], s[1][0] * b[0] + s[1][1] * b[1])
    return ((b[0].conjugate() * sb[0] + b[1].conjugate() * sb[1]) / 2).real


# ---------------------------------------------------------------- 1-2. the prepared doublet as a wave


def doublet_wave(b, I, Om, tau):
    """Phi(tau, z) = exp(-i w tau)/sqrt(I w) * sqrt2 (conj z1 b0 + conj z2 b1), w = sqrt3 Om."""
    w = math.sqrt(3) * Om
    amp = cmath.exp(-1j * w * tau) / math.sqrt(I * w)
    return lambda z1, z2: amp * math.sqrt(2) * (z1.conjugate() * b[0] + z2.conjugate() * b[1])


def wave_readings(b, I, Om, ht=1e-5, hr=1e-5):
    norm = q = kin = grad = 0.0
    spin = {"x": 0.0, "y": 0.0, "z": 0.0}
    phi0 = doublet_wave(b, I, Om, 0.0)
    phip, phim = doublet_wave(b, I, Om, ht), doublet_wave(b, I, Om, -ht)
    gens = {a: (inverse(rotation(a, hr)), inverse(rotation(a, -hr))) for a in spin}
    for chi, th, ph, wgt in PTS:
        z = zcoords(chi, th, ph)
        val = phi0(*z)
        vel = (phip(*z) - phim(*z)) / (2 * ht)
        norm += abs(val) ** 2 * wgt
        q += -I * (val.conjugate() * vel).imag * wgt
        kin += abs(vel) ** 2 * wgt
        grad += grad_sq(phi0, chi, th, ph) * wgt
        for a, (gp, gm) in gens.items():
            gphi = (phi0(*act(gp, z)) - phi0(*act(gm, z))) / (2 * hr)
            spin[a] += I * (vel.conjugate() * gphi).real * wgt
    energy = I / 2 * (kin + Om ** 2 * grad)
    return dict(norm_times_Iw=norm * I * math.sqrt(3) * Om, action=q, energy=energy,
                spin=spin, grad_sq_integral=grad)


def unit_profile_norms():
    """Normalized phi_+ = sqrt2 conj z1: norm 1, |grad|^2 integral 3, Laplacian eigenvalue -3."""
    f = lambda z1, z2: math.sqrt(2) * z1.conjugate()
    norm = sum(abs(f(*zcoords(c, t, p))) ** 2 * w for c, t, p, w in PTS)
    grad = sum(grad_sq(f, c, t, p) * w for c, t, p, w in PTS)
    probes = [(0.7, 1.1, 0.4), (1.9, 0.6, 2.5), (2.6, 2.2, 5.1)]
    eig = [(laplacian(f, *pt) / f(*zcoords(*pt))) for pt in probes]
    return dict(norm=norm, grad_sq_integral=grad, laplacian_over_value=[(e.real, e.imag) for e in eig])


# ---------------------------------------------------------------- one coefficient pair


def solve_rank(rows, cols, tol=1e-9):
    """Rank of a complex matrix by Gaussian elimination with partial pivoting."""
    m = [list(r) for r in rows]
    rank = 0
    for c in range(cols):
        piv = max(range(rank, len(m)), key=lambda r: abs(m[r][c]), default=None)
        if piv is None or abs(m[piv][c]) < tol:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        for r in range(len(m)):
            if r != rank and abs(m[r][c]) > 0:
                fac = m[r][c] / m[rank][c]
                m[r] = [x - fac * y for x, y in zip(m[r], m[rank])]
        rank += 1
    return rank


def one_pair_test():
    """Degree-one functions a.z + b.conj(z): four independent functions on S^3; the right
    character f(e^{i xi} z) = e^{-i xi} f(z) leaves a two-dimensional space (one pair)."""
    sample = [zcoords(c, t, p) for c, t, p, _ in PTS[::613]]
    basis = [lambda z: z[0], lambda z: z[1], lambda z: z[0].conjugate(), lambda z: z[1].conjugate()]
    rank_basis = solve_rank([[f(z) for f in basis] for z in sample], 4)
    out = {}
    for name, xi in (("quarter_turn", math.pi / 2), ("generic_angle_0.37", 0.37)):
        u = cmath.exp(1j * xi)
        cons = [[f((u * z[0], u * z[1])) - cmath.exp(-1j * xi) * f(z) for f in basis] for z in sample]
        out[name] = dict(constraint_rank=solve_rank(cons, 4), surviving_dimension=4 - solve_rank(cons, 4))
    return dict(independent_degree_one_functions=rank_basis, character=out)


# ---------------------------------------------------------------- exact finite statements


class G:
    """Gaussian rational a + b i with Fraction parts."""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        return G(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return G(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return G(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    def conj(self):
        return G(self.a, -self.b)

    def n2(self):
        return self.a * self.a + self.b * self.b


def readings_exact(b):
    q = b[0].n2() + b[1].n2()
    x = (b[0].conj() * b[1])
    return dict(Q=q, Sx=x.a, Sy=x.b, Sz=(b[0].n2() - b[1].n2()) / 2)


def thirds_exact():
    cases = []
    for b in ((G(1), G(0)), (G(2, -1), G(F(1, 2), 3)), (G(0, 5), G(-4, 1))):
        whole = readings_exact(b)
        third = (G(F(1, 3)) * b[0], G(F(1, 3)) * b[1])
        rt = readings_exact(third)
        summed = {k: 3 * v for k, v in rt.items()}
        cross = {k: whole[k] - summed[k] for k in whole}
        ok = all(summed[k] == whole[k] / 3 and cross[k] == 2 * whole[k] / 3 for k in whole)
        length = whole["Sx"] ** 2 + whole["Sy"] ** 2 + whole["Sz"] ** 2 == whole["Q"] ** 2 / 4
        cases.append(dict(b=[[str(c.a), str(c.b)] for c in b], whole={k: str(v) for k, v in whole.items()},
                          summed={k: str(v) for k, v in summed.items()}, thirds_and_cross_ok=ok,
                          spin_length_ok=length))
    return cases


def cube_roots_exact():
    # 1, -1/2 + (sqrt3/2) i, -1/2 - (sqrt3/2) i as (real, coefficient of sqrt3 in the imaginary part)
    roots = [(F(1), F(0)), (F(-1, 2), F(1, 2)), (F(-1, 2), F(-1, 2))]
    total = (sum(r[0] for r in roots), sum(r[1] for r in roots))
    # each is a root of x^3 = 1: check |r|^2 = 1 and the angles by floating point
    angles = [cmath.phase(complex(float(r[0]), float(r[1]) * math.sqrt(3))) for r in roots]
    return dict(sum_exact=[str(total[0]), str(total[1])], action_of_sum=str(total[0] ** 2 + 3 * total[1] ** 2),
                angles_over_2pi=[(a / (2 * math.pi)) % 1 for a in angles])


def return_test_exact():
    """e^{2 pi i Q/s} = 1 iff Q/s is an integer; for rational Q/s = p/r in lowest terms, iff r = 1."""
    out = []
    for q in (F(1, 3), F(1, 2), F(1), F(2), F(3, 2), F(0), F(-1)):
        integer = q.denominator == 1
        passes = integer and q > 0
        num = abs(cmath.exp(2j * math.pi * float(q)) - 1)
        out.append(dict(Q_over_s=str(q), exact_return=integer, complete_packet=passes, numeric_distance=num))
    return out


def curvature_route(Q=1.0, n=60, h=1e-6):
    """Connection a_phi = -i u_N^dagger d_phi u_N by finite differences, curvature d_theta a_phi,
    integrated over the coefficient sphere: should give 2 pi Q (I-sp N, GT)."""
    xs, ws = gauss_legendre(n)

    def uN(th, ph):
        return (complex(math.cos(th / 2)), cmath.exp(1j * ph) * math.sin(th / 2))

    def a_phi(th, ph):
        u, up, um = uN(th, ph), uN(th, ph + h), uN(th, ph - h)
        du = [(a - b) / (2 * h) for a, b in zip(up, um)]
        return (-1j * (u[0].conjugate() * du[0] + u[1].conjugate() * du[1])).real

    total = 0.0
    for x, w in zip(xs, ws):
        th = (x + 1) * math.pi / 2
        dens = (a_phi(th + 1e-4, 0.3) - a_phi(th - 1e-4, 0.3)) / 2e-4
        total += Q * dens * w * math.pi / 2 * 2 * math.pi
    return total


def turns():
    out = {}
    for axis in ("x", "y", "z"):
        for label, t in (("2pi", 2 * math.pi), ("4pi", 4 * math.pi)):
            g = rotation(axis, t)
            target = -1 if label == "2pi" else 1
            err = max(abs(g[0][0] - target), abs(g[1][1] - target), abs(g[0][1]), abs(g[1][0]))
            out[f"{axis}_{label}"] = err
    # Types.turn(theta) on b equals the z-axis lift g(z, theta) b
    b = (0.3 - 1.1j, 0.8 + 0.2j)
    lift_err = 0.0
    for t in (0.0, 1.3, 2 * math.pi, 4 * math.pi):
        g = rotation("z", t)
        gb = act(g, b)
        turn = (cmath.exp(-1j * t / 2) * b[0], cmath.exp(1j * t / 2) * b[1])
        lift_err = max(lift_err, abs(gb[0] - turn[0]), abs(gb[1] - turn[1]))
    # equal-arm comparison: input u = (1,0) split equally, one arm turned about z, recombined
    shares = []
    for t in (0.0, 2 * math.pi, 4 * math.pi):
        g = rotation("z", t)
        u = (1 + 0j, 0j)
        gu = act(g, u)
        port = ((u[0] + gu[0]) / 2, (u[1] + gu[1]) / 2)
        shares.append(abs(port[0]) ** 2 + abs(port[1]) ** 2)
    return dict(max_error_vs_minus_or_plus_one=out, turn_equals_z_lift_error=lift_err,
                port_shares_at_0_2pi_4pi=shares)


def scalar_branch(I=0.7, Om=1.3):
    """Constant nonzero displacement, zero velocity: Q, E and the three axis readings vanish;
    any nonzero velocity of a solution of a'' = 0 exceeds every bound."""
    c = 0.9 - 0.4j
    f = lambda z1, z2: c
    q = energy = 0.0
    spin = {a: 0.0 for a in SIGMA}
    for chi, th, ph, w in PTS[::7]:
        z = zcoords(chi, th, ph)
        vel = 0j  # a'(t) = 0, the conclusion being tested downstream
        q += -I * (f(*z).conjugate() * vel).imag * w
        energy += I / 2 * (abs(vel) ** 2 + Om ** 2 * grad_sq(f, chi, th, ph)) * w
        for a in SIGMA:
            gp, gm = inverse(rotation(a, 1e-5)), inverse(rotation(a, -1e-5))
            gphi = (f(*act(gp, z)) - f(*act(gm, z))) / 2e-5
            spin[a] += -I * (f(*z).conjugate() * gphi).imag * w
    lap = [abs(laplacian(f, *pt)) for pt in ((0.7, 1.1, 0.4), (2.0, 2.0, 3.0))]
    # a(t) = a0 + v t: first time |a| exceeds B
    escapes = []
    for v in (1e-3, -0.25, 3.0):
        a0, B = 0.9, 10.0
        t = (B + abs(a0) + 1) / abs(v)
        escapes.append(dict(velocity=v, time=t, value=a0 + v * t, exceeds=abs(a0 + v * t) > B))
    return dict(action=q, energy=energy, axis_readings=spin, laplacian_abs_at_probes=lap,
                nonzero_velocity_escapes=escapes)


def degree_three(I=0.7, Om=1.3, s=2.5):
    chi3 = lambda z1, z2: math.sqrt(12) * z2 * z1.conjugate() ** 2
    norm = sum(abs(chi3(*zcoords(c, t, p))) ** 2 * w for c, t, p, w in PTS)
    grad = sum(grad_sq(chi3, c, t, p) * w for c, t, p, w in PTS)
    probes = [(0.7, 1.1, 0.4), (1.9, 0.6, 2.5)]
    eig = [(laplacian(chi3, *pt) / chi3(*zcoords(*pt))) for pt in probes]
    # right character k = 1: chi3(e^{i xi} z) = e^{-i xi} chi3(z)
    z = zcoords(0.9, 1.3, 2.1)
    xi = 0.61
    u = cmath.exp(1j * xi)
    char_err = abs(chi3(u * z[0], u * z[1]) - cmath.exp(-1j * xi) * chi3(*z))
    w1, w3 = Om * math.sqrt(3), Om * math.sqrt(15)
    # energy of a positive-frequency chi3 packet with action s (amplitude sqrt(s/(I w3)))
    A2 = s / (I * w3)
    e3 = I / 2 * A2 * (w3 ** 2 * norm + Om ** 2 * grad)
    return dict(norm=norm, grad_sq_integral=grad, laplacian_over_value=[(e.real, e.imag) for e in eig],
                right_character_error=char_err, omega3_minus_omega1_over_Omega=(w3 - w1) / Om,
                frozen_decimal_gap=abs((math.sqrt(15) - math.sqrt(3)) - 2.140932), ratio=w3 / w1,
                ratio_minus_sqrt5=w3 / w1 - math.sqrt(5), energy3_at_action_s=e3, omega3_s=w3 * s,
                store_difference=e3 - math.sqrt(3) * Om * s, expected_difference=(math.sqrt(15) - math.sqrt(3)) * Om * s)


def decompositions():
    """The whole wave is unchanged while the labelled first summand's axial reading moves."""
    b = (complex(math.sqrt(2.5)), 0j)
    sample = [zcoords(c, t, p) for c, t, p, _ in PTS[::997]]
    prof = lambda c, z: math.sqrt(2) * (z[0].conjugate() * c[0] + z[1].conjugate() * c[1])
    rows = []
    for u in ((b[0], 0j), (0j, 1 + 0j), (1 + 0j, 0j), (0.5j, -0.3)):
        w = (0j, 1 + 0j)
        v = (b[0] - u[0] - w[0], b[1] - u[1] - w[1])
        total = (u[0] + v[0] + w[0], u[1] + v[1] + w[1])
        wave_diff = max(abs(prof(total, z) - prof(b, z)) for z in sample)
        rows.append(dict(first_summand=[(x.real, x.imag) for x in u], Sz_first=expectation(u, SIGMA["z"]),
                         whole_wave_max_difference=wave_diff))
    sz = F(5, 4)  # Sz of b = (sqrt 2.5, 0) is 2.5/2
    positive = {"thirds": str(F(1, 9) * sz), "half_quarter_quarter": str(F(1, 4) * sz)}
    return dict(same_whole_b=[(b[0].real, b[0].imag), (0, 0)], decompositions=rows,
                positive_first_readings=positive)


def measured_rows():
    text = (ROOT / "Quarks" / "Core" / "Evidence.lean").read_text(encoding="utf-8")

    def table(name):
        body = text.split(f"def {name}")[1].split("\n\n")[0]
        return body

    spin_body = table("measuredTwiceSpin")
    twice = {k: int(v) for k, v in re.findall(r"\.(H\w+) => some (\d+)", spin_body)}
    b_body = table("rosterB")
    bvals = {k: int(v) for k, v in re.findall(r"\.(H\w+) => (-?\d+)", b_body)}
    default_b = int(re.search(r"\| _ => (-?\d+)", b_body).group(1))
    sector = {"H01a": (1, 1, 0), "H01b": (1, 1, 0), "H15a": (0, 0, 0), "H15b": (0, 0, 0), "H15c": (0, 0, 0)}
    out = []
    for w, tj in twice.items():
        B = bvals.get(w, default_b)
        k, l, hh = sector[w]
        out.append(dict(whole=w, twice_j=tj, B=B, parity_ok=(-1) ** tj == (-1) ** abs(B),
                        sector=(k, l, hh), magnitude_ok=(tj == l == abs(k) + 2 * hh), floor_ok=tj >= abs(k)))
    delta_B = bvals.get("H06a", default_b)
    bideg_ok = all((p + q) % 2 == (q - p) % 2 and p + q - abs(q - p) == 2 * min(p, q)
                   for p in range(25) for q in range(25))
    return dict(rows=out, H06a=dict(B=delta_B, degree3_parity_ok=(-1) ** 3 == (-1) ** abs(delta_B),
                                    measured=("H06a" in twice)),
                bidegree_identities_p_q_below_25=bideg_ok)


def main():
    I, Om, s = 0.7, 1.3, 2.5
    prepared = wave_readings((complex(math.sqrt(s)), 0j), I, Om)
    generic_b = (0.4 - 1.2j, 0.9 + 0.3j)
    generic = wave_readings(generic_b, I, Om)
    generic_expected = dict(Q=abs(generic_b[0]) ** 2 + abs(generic_b[1]) ** 2,
                            S={a: expectation(generic_b, SIGMA[a]) for a in SIGMA})
    report = dict(
        constants=dict(I=I, Omega_S=Om, s_S=s),
        prepared_doublet=dict(computed=prepared, expected=dict(Q=s, S=(0, 0, s / 2), E=math.sqrt(3) * Om * s)),
        generic_doublet=dict(computed=generic, expected=generic_expected,
                             expected_E=math.sqrt(3) * Om * generic_expected["Q"]),
        normalized_lowest_profile=unit_profile_norms(),
        one_pair=one_pair_test(),
        thirds=thirds_exact(),
        cube_roots=cube_roots_exact(),
        return_test=return_test_exact(),
        curvature_integral_Q1=curvature_route(),
        turns=turns(),
        scalar=scalar_branch(),
        degree_three=degree_three(),
        decompositions=decompositions(),
        measured=measured_rows(),
    )
    OUT.write_text(json.dumps(report, indent=1, default=str) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=1, default=str))


if __name__ == "__main__":
    main()
