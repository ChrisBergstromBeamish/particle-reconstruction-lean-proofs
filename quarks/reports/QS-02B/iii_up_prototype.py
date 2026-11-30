#!/usr/bin/env python3
"""III-up bounded calculation process (the III-01 prototype used by III-up).

Standard library only.  Run:  python iii_up_prototype.py
Every block prints its numbers and asserts them against the closed forms
derived in the document.  Model units are the published ones:
  electric interval  L = pi, v = 1, mu = 1 (alpha = 2/pi), s_* = 1, kappa/e = 1
  colour loop        M = 1, nu = 2, normalized measure d theta/(2 pi)
  spin doublet       Q = |b|^2, S = (1/2) b^dagger sigma b, in units s_* = 1
Numbers quoted from the supplied documents as IMPORT (evaluated) are marked so.
"""
import math, cmath, itertools
from fractions import Fraction as Fr

PI = math.pi
LOG = []

def check(name, value, target, tol=1e-9):
    err = abs(value - target)
    if err > tol:
        raise AssertionError(f"FAIL {name}: got {value!r}, expected {target!r}, err {err:.3e}")
    LOG.append((name, value, target, err))
    return value

def head(title):
    print("\n" + "=" * 78 + "\n" + title + "\n" + "=" * 78)

# ---------------------------------------------------------------------------
# 1. Electric interval: components, modal readings and direct quadrature
# ---------------------------------------------------------------------------
ALPHA = 2.0 / PI          # alpha = 2 mu / L with mu = 1, L = pi

def circ(n, J, phi=0.0):
    """Circular component in mode n carrying circulation J (sense = sign of J)."""
    sigma = 1 if J >= 0 else -1
    return ("circ", n, math.sqrt(abs(J) / n), sigma, phi)

def line(n, I, phi=0.0, axis=0.0):
    """Linear component in mode n with ordinary action I along value-plane angle 'axis'."""
    return ("line", n, math.sqrt(2.0 * I / n), axis, phi)

def comp_X(c, t):
    """Value-plane vector X and its time derivative for one component."""
    if c[0] == "circ":
        _, n, r, s, phi = c
        X = (r * math.cos(n * t + phi), s * r * math.sin(n * t + phi))
        V = (-r * n * math.sin(n * t + phi), s * r * n * math.cos(n * t + phi))
    else:
        _, n, A, ax, phi = c
        a = A * math.cos(n * t + phi)
        da = -A * n * math.sin(n * t + phi)
        X = (a * math.cos(ax), a * math.sin(ax))
        V = (da * math.cos(ax), da * math.sin(ax))
    return X, V

def modes_of(wave):
    return sorted(set(c[1] for c in wave))

def modal(wave, t=0.37):
    """Analytic modal readings J_n, E_n, I_n (mu = 1, omega_n = n)."""
    out = {}
    for n in modes_of(wave):
        X = [0.0, 0.0]; V = [0.0, 0.0]
        for c in wave:
            if c[1] == n:
                x, v = comp_X(c, t)
                X[0] += x[0]; X[1] += x[1]; V[0] += v[0]; V[1] += v[1]
        J = X[0] * V[1] - X[1] * V[0]
        E = 0.5 * (V[0] ** 2 + V[1] ** 2 + n * n * (X[0] ** 2 + X[1] ** 2))
        out[n] = (J, E, E / n)
    return out

def totals(wave, t=0.37):
    m = modal(wave, t)
    return (sum(v[0] for v in m.values()), sum(v[1] for v in m.values()),
            sum(v[2] for v in m.values()))

def wave_at(wave, xi, t):
    """u, u_dot and u' at internal point xi."""
    u = [0.0, 0.0]; ud = [0.0, 0.0]; ux = [0.0, 0.0]
    for c in wave:
        n = c[1]
        x, v = comp_X(c, t)
        s, cs = math.sin(n * xi), n * math.cos(n * xi)
        u[0] += s * x[0]; u[1] += s * x[1]
        ud[0] += s * v[0]; ud[1] += s * v[1]
        ux[0] += cs * x[0]; ux[1] += cs * x[1]
    return u, ud, ux

def quad(wave, t, N=2048, profile=None):
    """Direct trapezoid quadrature of J = alpha int eps(u,u_dot) w d xi and E."""
    J = 0.0; E = 0.0
    for i in range(N + 1):
        xi = PI * i / N
        wq = (0.5 if i in (0, N) else 1.0) * PI / N
        u, ud, ux = wave_at(wave, xi, t)
        eps = u[0] * ud[1] - u[1] * ud[0]
        w = 1.0 if profile is None else profile(xi)
        J += wq * ALPHA * eps * w
        E += wq * 0.5 * ALPHA * (ud[0] ** 2 + ud[1] ** 2 + ux[0] ** 2 + ux[1] ** 2)
    return J, E

def fourier_readout(wave, k, M=64, N=1024):
    """Time average over one electric period of the circulation density times cos(2 k xi)."""
    acc = 0.0
    for j in range(M):
        t = 2 * PI * j / M
        J, _ = quad(wave, t, N, profile=lambda x: math.cos(2 * k * x))
        acc += J
    return acc / M

def reflect(wave):
    """Active value-plane reflection D(x1,x2) = (x1,-x2): reverses every sense."""
    out = []
    for c in wave:
        if c[0] == "circ":
            out.append(("circ", c[1], c[2], -c[3], c[4]))
        else:
            out.append(("line", c[1], c[2], -c[3], c[4]))
    return out

def multiplier(J):
    return cmath.exp(2j * PI * J)

# Preparations on the electric interval (shares in units of e, modes chosen below)
PH = (0.0, PI / 2, PI)
P3 = [circ(1, 2/3, PH[0]), circ(2, 2/3, PH[1]), circ(3, -1/3, PH[2])]     # uud thirds
PH2 = [circ(1, 1/2), circ(2, 1/2)]                                         # AS halves
P1 = [circ(1, 1.0)]                                                        # one unit circle
N3 = [circ(1, 2/3), circ(2, -1/3, PI / 2), circ(3, -1/3, PI)]              # udd thirds
PIP = [circ(1, 2/3), circ(2, 1/3, PI / 2)]                                 # u dbar
DPP = [circ(1, 2/3), circ(2, 2/3, PI / 2), circ(3, 2/3, PI)]               # uuu
UP_ALONE = [circ(1, 2/3)]                                                  # separated up
PIM = reflect(PIP)                                                         # D(pi+)
PBAR = reflect(P3)                                                         # D(p)

head("1. Electric shares inside wholes: modal readings, quadrature and return")
cases = [("p, thirds (u,u,d)", P3, 1.0, 3.0, 5/3),
         ("p, AS halves", PH2, 1.0, 1.5, 1.0),
         ("p, one unit circle", P1, 1.0, 1.0, 1.0),
         ("n, thirds (u,d,d)", N3, 0.0, 7/3, 4/3),
         ("pi+, (u, dbar)", PIP, 1.0, 4/3, 1.0),
         ("pi- = D(pi+)", PIM, -1.0, 4/3, 1.0),
         ("Delta++, (u,u,u)", DPP, 2.0, 4.0, 2.0),
         ("pbar = D(p)", PBAR, -1.0, 3.0, 5/3),
         ("separated up", UP_ALONE, 2/3, 2/3, 2/3)]
for name, wv, Jt, Et, It in cases:
    J, E, I = totals(wv)
    Jq, Eq = quad(wv, 1.4)
    check(name + " J modal", J, Jt); check(name + " E modal", E, Et); check(name + " I modal", I, It)
    check(name + " J quadrature", Jq, Jt, 1e-8); check(name + " E quadrature", Eq, Et, 1e-8)
    mu = multiplier(J)
    print(f"{name:24s} J_n={[round(v[0],6) for v in modal(wv).values()]}  "
          f"E_n={[round(v[1],6) for v in modal(wv).values()]}  J={J:.6f} E={E:.6f} I={I:.6f}  "
          f"e^(2 pi i J)={mu.real:+.6f}{mu.imag:+.6f}i")
check("D applied twice returns the thirds proton", 1.0 if reflect(reflect(P3)) == P3 else 0.0, 1.0, 0.0)
check("up alone multiplier real", multiplier(2/3).real, -0.5)
check("up alone multiplier imag", multiplier(2/3).imag, -math.sqrt(3) / 2)
check("anti-up alone multiplier imag", multiplier(-2/3).imag, math.sqrt(3) / 2)
for t in (0.0, 0.9, 2.3, 5.1):                       # persistence of each modal J_n
    for n, v in modal(P3, t).items():
        check(f"P3 J_{n} persists t={t}", v[0], [2/3, 2/3, -1/3][n - 1])

head("2. The Fourier readout of the circulation density: <J[cos 2k xi]> = -J_k/2")
for name, wv in (("p thirds", P3), ("p halves", PH2), ("p one circle", P1), ("n thirds", N3),
                 ("Delta++", DPP), ("pbar", PBAR)):
    m = modal(wv)
    row = []
    for k in (1, 2, 3, 4):
        R = fourier_readout(wv, k)
        Jk = m[k][0] if k in m else 0.0
        check(f"{name} readout k={k}", R, -Jk / 2, 1e-7)
        row.append(round(-2 * R, 6))
    print(f"{name:14s} recovered (J_1..J_4) = {row}")

head("3. Same-mode coherent shares: cross terms in charge and energy")
for phi, fac in ((0.0, 4.0), (PI / 2, 2.0), (PI, 0.0), (PI / 3, 3.0)):
    wv = [circ(1, 2/3, 0.0), circ(1, 2/3, phi)]       # two equal same-sense ups in mode 1
    J, E, I = totals(wv)
    check(f"two ups same mode phi={phi:.4f} factor", 2 + 2 * math.cos(phi), fac, 1e-12)
    check(f"two ups same mode phi={phi:.4f} J", J, (2/3) * fac)
    check(f"two ups same mode phi={phi:.4f} E", E, (2/3) * fac)
    print(f"phi={phi:.6f}: J={J:.6f}  E={E:.6f}  factor |1+e^(i phi)|^2={fac:.6f}")
uubar = [circ(1, 2/3, 0.0), ("circ", 1, math.sqrt(2/3), -1, 0.7)]   # u and D-partner, same mode, any phase
J, E, I = totals(uubar)
check("u + ubar same mode J", J, 0.0); check("u + ubar same mode E", E, 4/3)
neg = [circ(1, 2/3, 0.0), circ(1, 2/3, PI)]                       # u and its negative
J, E, I = totals(neg)
check("u + (-u) J", J, 0.0); check("u + (-u) E", E, 0.0, 1e-12)
lin1 = [line(1, 4/3)]                                             # linear wave I = 4/3
J, E, I = totals(lin1)
check("linear wave J", J, 0.0); check("linear wave E", E, 4/3)
print("u+ubar same mode: J=0, E=4/3 (=E_u+E_ubar); u+(-u): J=0, E=0; linear I=4/3: J=0, E=4/3")

head("4. Return multiplier of share collections versus the dictionary baryon count")
SH = {"u": (Fr(2, 3), Fr(1, 3)), "d": (Fr(-1, 3), Fr(1, 3)),
      "ubar": (Fr(-2, 3), Fr(-1, 3)), "dbar": (Fr(1, 3), Fr(-1, 3))}
count = 0
for nu, nd, nub, ndb in itertools.product(range(4), repeat=4):
    q = nu * SH["u"][0] + nd * SH["d"][0] + nub * SH["ubar"][0] + ndb * SH["dbar"][0]
    b = nu * SH["u"][1] + nd * SH["d"][1] + nub * SH["ubar"][1] + ndb * SH["dbar"][1]
    lhs = cmath.exp(2j * PI * float(q)); rhs = cmath.exp(-2j * PI * float(b))
    check(f"multiplier=exp(-2 pi i B) {nu,nd,nub,ndb}", abs(lhs - rhs), 0.0, 1e-12)
    assert (q.denominator == 1) == (b.denominator == 1)
    assert q + b == (nu - nub)          # Q + B = N_U (the BN-E15 relation u = Q + B)
    count += 1
print(f"{count} collections: exp(2 pi i Q) = exp(-2 pi i B) and Q integral <=> B integral; Q+B = N_U")

head("5. Least electric energy over mode placements of a share list (omega_n = n)")
def least_energy(shares):
    best = None
    for perm in itertools.permutations(range(1, len(shares) + 1)):
        e = sum(abs(s) * n for s, n in zip(shares, perm))
        if best is None or e < best[0] - 1e-15:
            best = (e, perm)
    return best
for name, shares, target in (("p (2/3,2/3,-1/3)", [2/3, 2/3, -1/3], 3.0),
                             ("n (2/3,-1/3,-1/3)", [2/3, -1/3, -1/3], 7/3),
                             ("pi+ (2/3,1/3)", [2/3, 1/3], 4/3),
                             ("Delta++ (2/3,2/3,2/3)", [2/3, 2/3, 2/3], 4.0),
                             ("d as six shares", [2/3, 2/3, -1/3, 2/3, -1/3, -1/3], 9.0),
                             ("p halves (1/2,1/2)", [1/2, 1/2], 1.5)):
    e, perm = least_energy(shares)
    check("least energy " + name, e, target)
    print(f"{name:26s} least E_Q = {e:.6f} omega_1 s_*  at modes {perm}")

head("6. Charged complete-product tuples allowed by the electric capacity")
def charged_tuples(total, budget):
    out = set()
    for k in range(1, budget + 1):
        for tup in itertools.product([m for m in range(-budget, budget + 1) if m != 0], repeat=k):
            if sum(tup) == total and sum(abs(m) for m in tup) <= budget:
                out.add(tuple(sorted(tup, reverse=True)))
    return sorted(out)
for budget in (1, 2, 3):
    tl = charged_tuples(1, budget)
    print(f"sum m = 1, sum |m| <= {budget}: {tl}")
check("tuples at budget 3", len(charged_tuples(1, 3)), 3)
check("tuples at budget 1", len(charged_tuples(1, 1)), 1)

# ---------------------------------------------------------------------------
# 7. Colour loop: the three-line wave, its reflection and a meson-type pairing
# ---------------------------------------------------------------------------
head("7. Colour loop lines (M=1, nu=2): energies, signed readings, trial counts")
NU = 2.0
def colour_quad(lines, tau, N=1024):
    """lines: dict m -> complex a_m. Returns E_C, J_C by quadrature on the loop."""
    E = 0.0; J = 0.0
    for i in range(N):
        th = 2 * PI * i / N
        w = p = wth = 0.0
        for m, a in lines.items():
            om = NU * abs(m)
            ph = cmath.exp(1j * (m * th - om * tau))
            w += math.sqrt(2) * (a * ph).real
            p += math.sqrt(2) * (a * (-1j * om) * ph).real
            wth += math.sqrt(2) * (a * (1j * m) * ph).real
        E += 0.5 * (p * p + NU * NU * wth * wth) / N
        J += -(p * wth) / N
    return E, J
W3 = {m: cmath.exp(1j * f) / (math.sqrt(24) * m) for m, f in ((0.5, 0.0), (1.5, PI / 2), (2.5, PI))}
for m, a in W3.items():
    Em = (NU * m) ** 2 * abs(a) ** 2; Jm = Em / NU
    check(f"line {m} E", Em, 1/6); check(f"line {m} J", Jm, 1/12)
E, J = colour_quad(W3, 0.31)
check("three-line E_C", E, 0.5, 1e-10); check("three-line J_C", J, 0.25, 1e-10)
Wr = {-m: a for m, a in W3.items()}                 # marked-loop reflection a_m -> a_-m
E, J = colour_quad(Wr, 0.31)
check("reflected E_C", E, 0.5, 1e-10); check("reflected J_C", J, -0.25, 1e-10)
Jstar = 0.25
print(f"three-line wave: E_C=0.5, J_C=0.25, trial count J_C/J_* = {0.25/Jstar}; each line 1/3; reflection -> -1")
MES = {0.5: 1 / (math.sqrt(24) * 0.5), -0.5: 1 / (math.sqrt(24) * 0.5)}   # q line and its reflection, same band
E, J = colour_quad(MES, 0.0)
check("meson pairing J_C", J, 0.0, 1e-12); check("meson pairing E_C", E, 1/3, 1e-10)
print("q line + reflected line in the same band: J_C = 0, E_C = 1/3 (energy of both lines retained)")

# ---------------------------------------------------------------------------
# 8. Spin doublet: one coefficient pair, coherent shares are not additive
# ---------------------------------------------------------------------------
head("8. Spin: shares of one lowest doublet and the complete-packet test")
SX = ((0, 1), (1, 0)); SY = ((0, -1j), (1j, 0)); SZ = ((1, 0), (0, -1))
def spinvec(b):
    def ex(s):
        return (b[0].conjugate() * (s[0][0] * b[0] + s[0][1] * b[1]) +
                b[1].conjugate() * (s[1][0] * b[0] + s[1][1] * b[1])).real / 2
    return (ex(SX), ex(SY), ex(SZ))
b_whole = (1 + 0j, 0j)                                    # Q = 1, S = (0,0,1/2)
parts = [(b_whole[0] / 3, b_whole[1] / 3)] * 3             # three equal coherent thirds of b
Ssum = [sum(spinvec(p)[i] for p in parts) for i in range(3)]
Sw = spinvec(b_whole)
check("whole S_z", Sw[2], 0.5)
Qparts = sum(abs(p[0]) ** 2 + abs(p[1]) ** 2 for p in parts)
check("sum of share actions", Qparts, 1/3); check("sum of share S_z", Ssum[2], 1/6)
print(f"whole Q = 1, S_z = 1/2; three coherent thirds of b: sum of share actions = {Qparts:.6f}, "
      f"sum of share S_z = {Ssum[2]:.6f}; the cross terms 2 sum Re(b_i^dag b_j) carry {1-Qparts:.6f}")
three_units = [(1 + 0j, 0j), (cmath.exp(2j * PI / 3), 0j), (cmath.exp(4j * PI / 3), 0j)]
bsum = (sum(p[0] for p in three_units), sum(p[1] for p in three_units))
check("three unit packets in one doublet can sum to Q=0", abs(bsum[0]) ** 2 + abs(bsum[1]) ** 2, 0.0, 1e-12)
for frac, ok in ((1/3, False), (1/2, False), (1.0, True), (2.0, True)):
    mlt = cmath.exp(2j * PI * frac)
    check(f"complete spin packet Q={frac} closes", 1.0 if abs(mlt - 1) < 1e-12 else 0.0, 1.0 if ok else 0.0)
print("complete spin packet closes only for integer Q/s_*: 1/3 and 1/2 fail, 1 and 2 pass")

# ---------------------------------------------------------------------------
# 9. Charge-coupling receiver (EQP4) driven by the thirds proton; share split
# ---------------------------------------------------------------------------
head("9. EQP4 receiver with J_Q = 1 (thirds proton): pulse lambda = sin^2 t on [0, pi]")
def rk4(f, y, t0, t1, n):
    h = (t1 - t0) / n; t = t0
    for _ in range(n):
        k1 = f(t, y)
        k2 = f(t + h / 2, [y[i] + h / 2 * k1[i] for i in range(len(y))])
        k3 = f(t + h / 2, [y[i] + h / 2 * k2[i] for i in range(len(y))])
        k4 = f(t + h, [y[i] + h * k3[i] for i in range(len(y))])
        y = [y[i] + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(len(y))]
        t += h
    return y
G = math.sqrt(3) / 8                                     # g q_Q q_s C at q_Q = 1 (kappa = 1)
def eqp4(t, y, JQ=1.0):
    z, zd, phi, imp = y
    lam = math.sin(t) ** 2
    Fz = -G * JQ * lam * math.cos(z)                    # eta = omega = kappa_E = 1
    return [zd, -z + Fz, G * lam * math.sin(z), Fz]     # phi' = Omega ; imp' = F_z
z, zd, phi, imp = rk4(eqp4, [0.0, 0.0, 0.0, 0.0], 0.0, PI, 20000)
W = 0.5 * (z * z + zd * zd)
check("EQP4 z(pi)", z, -0.286967010141, 1e-9); check("EQP4 z'(pi)", zd, 0.001316359474, 1e-9)
check("EQP4 W", W, 0.041175898856, 1e-9); check("EQP4 phase", phi, -0.0304933327844, 1e-9)
for name, Jn in (("up mode 1", 2/3), ("up mode 2", 2/3), ("down mode 3", -1/3)):
    print(f"  {name}: share of receiver impulse = {Jn * imp:.9f}  (fraction {Jn})")
print(f"z={z:.12f} z'={zd:.12f} W={W:.12f} E_0, added phase={phi:.13f} rad, total impulse={imp:.12f}")
z2, zd2, phi2, imp2 = rk4(lambda t, y: eqp4(t, y, JQ=-1.0), [0.0, 0.0, 0.0, 0.0], 0.0, PI, 20000)
print(f"antiproton (J_Q=-1): z={z2:.12f}, impulse={imp2:.12f} (initial acceleration reversed)")
z0, zd0, _, imp0 = rk4(lambda t, y: eqp4(t, y, JQ=0.0), [0.0, 0.0, 0.0, 0.0], 0.0, PI, 2000)
check("neutral whole impulse", imp0, 0.0, 1e-15)
# controller work: dW/dt = (partial_t H)_explicit = G J_Q lambda_dot sin z, lambda_dot = sin 2t
def eqp4_work(t, y):
    z, zd, w = y
    lam = math.sin(t) ** 2
    return [zd, -z - G * lam * math.cos(z), G * math.sin(2 * t) * math.sin(z)]
zw, zdw, Wc = rk4(eqp4_work, [0.0, 0.0, 0.0], 0.0, PI, 20000)
HE = 0.5 * (zw * zw + zdw * zdw)
check("controller work = final receiver energy (U(pi)=0)", Wc, HE, 1e-12)
print(f"controller work = {Wc:.12f}; final receiver energy = {HE:.12f}; residual = {Wc-HE:.2e}")
# electric branch residual for two candidate transition branches (units s_*)
D_classified = (1 + (-1) + 0) - (0)          # hadron 0 -> +1, electron 0 -> -1, antineutrino 0
D_no_electron = (1 + 0) - (0)
check("branch residual, classified", D_classified, 0); check("branch residual, electron omitted", D_no_electron, 1)
print("electric branch residuals: classified n -> p e antinu: 0; electron omitted: +1")

# ---------------------------------------------------------------------------
# 10. Gravitational-coupling held receiver (GP6 stroke): actuator work
# ---------------------------------------------------------------------------
head("10. GP6 stroke: z'' + f z = 0, f = 5/4 + s/2, s in [0,1]")
zg, zgd = rk4(lambda s, y: [y[1], -(1.25 + 0.5 * s) * y[0]], [1.0, 0.0], 0.0, 1.0, 20000)
Eg1 = 0.5 * (zgd ** 2 + 1.75 * zg ** 2)
check("GP6 z(1)", zg, 0.374772244260, 1e-10); check("GP6 z'(1)", zgd, -1.153976177487, 1e-10)
check("GP6 W_act", Eg1 - 0.625, 0.163727964788, 1e-10)
print(f"(z,z')_1 = ({zg:.12f}, {zgd:.12f}); W_act = {Eg1-0.625:.12f}")
# passive versus physical rotation of the registered axis in a principal-axis tide
T1, T2 = 0.3, -0.1
def Tee(theta, rot=0.0):
    e = (math.cos(theta + rot), math.sin(theta + rot))
    c, s = math.cos(rot), math.sin(rot)
    # passive: rotate both the tide and the axis by rot
    Txx = T1 * c * c + T2 * s * s; Tyy = T1 * s * s + T2 * c * c; Txy = (T1 - T2) * c * s
    return e[0] ** 2 * Txx + 2 * e[0] * e[1] * Txy + e[1] ** 2 * Tyy
check("passive rotation leaves T_ee", Tee(0.4, 0.9), T1 * math.cos(0.4) ** 2 + T2 * math.sin(0.4) ** 2, 1e-12)
hh = 1e-6
dT = (T1 * math.cos(0.4 + hh) ** 2 + T2 * math.sin(0.4 + hh) ** 2) - (T1 * math.cos(0.4 - hh) ** 2 + T2 * math.sin(0.4 - hh) ** 2)
check("physical tilt dT_ee/dtheta", dT / (2 * hh), (T2 - T1) * math.sin(0.8), 1e-8)
print("passive rotation: T_ee unchanged; physical tilt: dT_ee/dtheta = (T2 - T1) sin 2 theta")

# ---------------------------------------------------------------------------
# 11. Flavour port transfer (I-fl G4): exact driven pure-to-pure change
# ---------------------------------------------------------------------------
head("11. Flavour ports: (sqrt2, 0) -> (0, 1) in T = 2 pi, I_F = omega_1 = 1")
T = 2 * PI
def fl_drive(t, y):
    x1, v1, x2, v2, w1, w2 = y
    h1, h2 = -math.sqrt(2), 1.0
    f1 = -2 * 1 * 1 * h1 * math.sin(1 * t) / T
    f2 = -2 * 1 * 2 * h2 * math.sin(2 * t) / T
    return [v1, -1 * x1 + f1, v2, -4 * x2 + f2, f1 * v1, f2 * v2]
x1, v1, x2, v2, w1, w2 = rk4(fl_drive, [math.sqrt(2), 0.0, 0.0, 0.0, 0.0, 0.0], 0.0, T, 40000)
check("flavour x1(T)", x1, 0.0, 1e-9); check("flavour x2(T)", x2, 1.0, 1e-9)
check("flavour port 1 work", w1, -1.0, 1e-9); check("flavour port 2 work", w2, 2.0, 1e-9)
print(f"x(T) = ({x1:.9f}, {x2:.9f}); port works ({w1:.9f}, {w2:.9f}); net supplied {w1+w2:.9f}")

# ---------------------------------------------------------------------------
# 12. The specified colour separation scan (II-sF S1), an EXPLANATION reading
# ---------------------------------------------------------------------------
head("12. Colour scan E = 2 + 2 H(R) Re D, H = exp(-R^2/(8 sigma^2)), delta = 0, phi = pi/2, R = 2 sigma")
H = math.exp(-0.5); ReD = math.sqrt(3) / 4
check("scan energy", 2 + 2 * H * ReD, 2.52527096, 1e-8)
check("scan radial derivative", (2 / 2) * H * ReD, 0.26263548, 1e-8)
check("scan torque", math.sqrt(3) / 4 * H * (0 - 1), -0.26263548, 1e-8)
print(f"E = {2+2*H*ReD:.8f}, -dE/dR = {H*ReD:.8f}/sigma, -dE/d delta = {-math.sqrt(3)/4*H:.8f}")
# reversed quadratures: E = 2 - sqrt3 H(R); curvature at R = 0 by a centred second difference (sigma = 1)
Erev = lambda R: 2 - math.sqrt(3) * math.exp(-R * R / 8)
hR = 1e-4
curv = (Erev(hR) - 2 * Erev(0.0) + Erev(-hR)) / hR ** 2
check("reversed scan curvature at R=0", curv, math.sqrt(3) / 4, 1e-6)
check("reversed scan contrast", Erev(1e6) - Erev(0.0), math.sqrt(3), 1e-12)
print(f"reversed: E''(0) = {curv:.8f} = sqrt3/4 per sigma^2; contrast = {Erev(1e6)-Erev(0.0):.8f}")
# the CE owner table (units Gamma Q_s) used in the local event
before = [Fr(21, 4), Fr(1, 4), Fr(1), Fr(1, 4)]
after_p = [Fr(5), Fr(1, 4), Fr(3, 2), Fr(0)]
after_m = [Fr(6), Fr(1, 4), Fr(1, 2), Fr(0)]
for name, row in (("before", before), ("after +", after_p), ("after -", after_m)):
    check("CE owner total " + name, float(sum(row)), 6.75, 0.0)
print("CE owner totals: before 27/4, after + 27/4, after - 27/4")

# ---------------------------------------------------------------------------
# 13. Two-body receipts with the supplied evaluated rest energies (IMPORT)
# ---------------------------------------------------------------------------
head("13. Kinematics (MeV, c = 1). Inputs quoted in HD and DY, IMPORT as evaluations")
m_e, m_mu, m_pi = 0.51099895, 105.6583755, 139.57039     # HD section 11
m_n, Q_beta, B_d = 939.5654, 0.782, 2.225                 # DY: free neutron, release, deuteron binding
m_p = m_n - m_e - Q_beta                                  # proton rest energy implied by DY's two numbers
m_d = m_p + m_n - B_d
def two_body(W, D1, D2):
    H1 = (W * W + D1 * D1 - D2 * D2) / (2 * W)
    p = math.sqrt((W * W - (D1 + D2) ** 2) * (W * W - (D1 - D2) ** 2)) / (2 * W)
    return H1, W - H1, p
Hmu, Hnu, pmu = two_body(m_pi, m_mu, 0.0)
print(f"pi+ -> mu+ nu: p = {pmu:.6f}, E_mu = {Hmu:.6f}, T_mu = {Hmu-m_mu:.6f}, E_nu = {Hnu:.6f}")
check("pion two-body momentum closed form", pmu, (m_pi ** 2 - m_mu ** 2) / (2 * m_pi), 1e-12)
He, Hp, pe = two_body(m_n, m_e, m_p)
print(f"n -> p e (antineutrino at zero energy): electron T_max = {He-m_e:.6f}, proton recoil T = {Hp-m_p:.6f}")
Eth = ((m_n + m_e) ** 2 - m_p ** 2) / (2 * m_p)
print(f"antineutrino + p -> e+ + n threshold: E_nu = {Eth:.6f}")
print(f"implied proton rest energy m_p = m_n - m_e - Q_beta = {m_p:.6f}; m_d = {m_d:.6f}")
for pb in (200.0, 298.0, 400.0):
    Epi = math.sqrt(pb * pb + m_pi * m_pi)
    s = m_pi ** 2 + m_p ** 2 + 2 * m_p * Epi
    W_ = math.sqrt(s)
    H1, H2, pst = two_body(W_, m_pi, m_p)
    # proton recoil in the laboratory for CM scattering angle 90 degrees
    beta = pb / (Epi + m_p); gam = 1 / math.sqrt(1 - beta ** 2)
    Ep_lab = gam * (H2 + beta * pst * math.cos(PI / 2 + PI))   # proton opposite to pion in CM
    print(f"pi+ p: p_beam = {pb:6.1f} -> sqrt(s) = {W_:9.4f}, p* = {pst:8.4f}, "
          f"proton lab T at theta*=90 deg = {Ep_lab - m_p:7.4f}")
Eg = (m_p + m_n) - m_d      # at rest, before the photon recoil correction
Eg_rec = ((m_p + m_n) ** 2 - m_d ** 2) / (2 * (m_p + m_n))
print(f"p + n (at rest) -> d + gamma: E_gamma = {Eg_rec:.6f} (recoil correction {Eg-Eg_rec:.6e})")
lam_pi = 1 / 2.6033e-8
print(f"pi+ decay constant lambda = r p = 1/tau = {lam_pi:.6e} s^-1 (tau IMPORT, DY)")

# peak beam momentum for an invariant energy W_R (the resonance name value 1232, IMPORT)
W_R = 1232.0
E_peak = (W_R ** 2 - m_pi ** 2 - m_p ** 2) / (2 * m_p)
print(f"invariant energy {W_R} MeV is reached at p_beam = {math.sqrt(E_peak**2 - m_pi**2):.4f} MeV/c")
dspin = math.sqrt(15) - math.sqrt(3)
check("spin degree-three minus doublet frequency factor", dspin, 2.140932, 1e-6)
print(f"(sqrt15 - sqrt3) = {dspin:.6f}; candidate Omega s_* = (1232 - m_p)/(sqrt15 - sqrt3) = {(W_R - m_p)/dspin:.4f} MeV (UNTRACED use)")

# ---------------------------------------------------------------------------
# 14. Classified rows that carry an up assignment: residual and dictionary counts
# ---------------------------------------------------------------------------
head("14. BN-E01 rows with up content: D_h = 2(Q - I3) - B - H_f, u = Q + B, d = 2B - Q")
ROWS = [  # name, Q, I3, B, S, C, B'   (BN-E01; classifications IMPORT, charges OBSERVED as reported)
    ("p", 1, Fr(1, 2), 1, 0, 0, 0), ("n", 0, Fr(-1, 2), 1, 0, 0, 0),
    ("pbar", -1, Fr(-1, 2), -1, 0, 0, 0),
    ("pi+", 1, 1, 0, 0, 0, 0), ("pi0", 0, 0, 0, 0, 0, 0), ("pi-", -1, -1, 0, 0, 0, 0),
    ("Delta++", 2, Fr(3, 2), 1, 0, 0, 0), ("Delta+", 1, Fr(1, 2), 1, 0, 0, 0),
    ("Delta0", 0, Fr(-1, 2), 1, 0, 0, 0), ("Delta-", -1, Fr(-3, 2), 1, 0, 0, 0),
    ("K+", 1, Fr(1, 2), 0, 1, 0, 0), ("K-", -1, Fr(-1, 2), 0, -1, 0, 0),
    ("Sigma+", 1, 1, 1, -1, 0, 0), ("Lambda0", 0, 0, 1, -1, 0, 0), ("Xi0", 0, Fr(1, 2), 1, -2, 0, 0),
    ("D0", 0, Fr(-1, 2), 0, 0, 1, 0), ("B+", 1, Fr(1, 2), 0, 0, 0, 1),
    ("u (comparison entry)", Fr(2, 3), Fr(1, 2), Fr(1, 3), 0, 0, 0),
    ("ubar (comparison entry)", Fr(-2, 3), Fr(-1, 2), Fr(-1, 3), 0, 0, 0)]
for name, Q, I3, B, S, C, Bp in ROWS:
    Hf = S + C + Bp
    D = 2 * (Q - I3) - B - Hf
    assert D == 0, name
    print(f"{name:24s} Q={str(Q):>5s} I3={str(I3):>5s} B={str(B):>5s} H_f={Hf:>2}  D_h={D}  "
          f"(u,d)=({Q+B},{2*B-Q})  sum r = 2I3+B+S+C+B' = {2*I3+B+S+C+Bp} = 2Q")
print("all listed rows have D_h = 0; for p, n, pi+ the BN-E15 dictionary gives (2,1), (1,2), (1,-1)")

head("SUMMARY")
print(f"{len(LOG)} assertions passed.")
