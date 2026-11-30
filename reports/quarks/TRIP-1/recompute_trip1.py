"""Independent recomputation for the TRIP-1 review (reviewer's own route; numpy only)."""
import cmath
import math
import numpy as np

out = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)

# 1. Part A bound |sum_{n<N} e^{2 pi i n x}| <= 1/|sin(pi x)|, and the averages.
say("== 1. Part A bound ==")
worst_ratio = 0.0
for x in [0.5, 1/3, 0.25, 0.1, 0.01, 0.999, 1.5, -0.37, math.sqrt(2), math.pi]:
    bound = 1/abs(math.sin(math.pi*x))
    mx = 0.0
    for N in list(range(0, 400)) + [1000, 5000, 20000]:
        S = sum(cmath.exp(2j*math.pi*n*x) for n in range(N)) if N <= 400 else \
            (1 - cmath.exp(2j*math.pi*N*x))/(1 - cmath.exp(2j*math.pi*x))
        mx = max(mx, abs(S))
    worst_ratio = max(worst_ratio, mx/bound)
    avg = abs((1 - cmath.exp(2j*math.pi*20000*x))/(1 - cmath.exp(2j*math.pi*x)))/20000
    say(f"x={x:.6f} max_N|S_N|={mx:.6f} bound={bound:.6f} ratio={mx/bound:.6f} |avg_20000|={avg:.2e}")
say("worst ratio max|S|/bound =", round(worst_ratio, 9), "(must be <= 1)")
for x in [0, 1, 2, -3]:
    say(f"integer x={x}: avg over N=7 ->", sum(cmath.exp(2j*math.pi*n*x) for n in range(7))/7)

# 2. Electric thirds: one mode, circular actions 2/3 and 1/3 (s = 1).
say("== 2. Electric thirds ==")
# 2-d oscillator mode, unit mass and frequency: z_k = (x_k + i p_k)/sqrt2; circular b_{+-} = (z1 -+ i z2)/sqrt2.
def circ(Xv, Pv):
    z1 = (Xv[0] + 1j*Pv[0])/math.sqrt(2); z2 = (Xv[1] + 1j*Pv[1])/math.sqrt(2)
    return (z1 - 1j*z2)/math.sqrt(2), (z1 + 1j*z2)/math.sqrt(2)
def from_circ(bp, bm):
    z1 = (bp + bm)/math.sqrt(2); z2 = (bm - bp)/(1j*math.sqrt(2))
    return np.array([z1.real, z2.real])*math.sqrt(2), np.array([z1.imag, z2.imag])*math.sqrt(2)
bp, bm = math.sqrt(2/3), math.sqrt(1/3)
Xv, Pv = from_circ(bp, bm)
bp2, bm2 = circ(Xv, Pv)
eps = Xv[0]*Pv[1] - Xv[1]*Pv[0]
say("round trip of circular coords ok:", abs(bp2-bp) < 1e-12 and abs(bm2-bm) < 1e-12)
say("common oscillator phase reading I = |b+|^2+|b-|^2 =", round(abs(bp)**2+abs(bm)**2, 12))
say("signed reading |b+|^2-|b-|^2 =", round(abs(bp)**2-abs(bm)**2, 12), " eps(X,P) =", round(eps, 12))
# value-plane turn: line integral of P.dX along R_psi, numerically.
def rot(psi, v):
    c, s_ = math.cos(psi), math.sin(psi)
    return np.array([c*v[0]-s_*v[1], s_*v[0]+c*v[1]])
K = 20000
psis = np.linspace(0, 2*math.pi, K+1)
acc = 0.0
for i in range(K):
    a, b = psis[i], psis[i+1]; mid = 0.5*(a+b)
    dX = rot(b, Xv) - rot(a, Xv)
    acc += float(np.dot(rot(mid, Pv), dX))
say("closed integral of P.dX over the value-plane turn =", round(acc, 6), " 2*pi*J_Q =", round(2*math.pi*eps, 6))
say("value-plane turn returns data:", np.allclose(rot(2*math.pi, Xv), Xv) and np.allclose(rot(2*math.pi, Pv), Pv))
say("whole-turn on common phase (I=1):", abs(cmath.exp(2j*math.pi*1.0)-1) < 1e-12,
    " on value-plane turn (J=1/3):", abs(cmath.exp(2j*math.pi/3)-1) < 1e-12,
    " multiplier e^{2 pi i/3} =", cmath.exp(2j*math.pi/3))

# 3. I-in example: J1 = 1/2, J2 = 1/4 at degrees 1, 2 (s = 1).
say("== 3. Inertia example ==")
J = [0.5, 0.25]; deg = [1, 2]
Q = sum(J); EoverNu = sum(d*j for d, j in zip(deg, J))
say("Q =", Q, " E/nu =", EoverNu, " Q whole:", abs(Q-round(Q)) < 1e-12, " E/nu whole:", abs(EoverNu-round(EoverNu)) < 1e-12)

# 4. Colour: neutral pair, circuit returns, cycle actions by direct integration of -Im sum conj(b) db.
say("== 4. Colour ==")
def colour_readings(bands, c, nu):
    m = [b + 0.5 for b in bands]
    JC = sum(mi*abs(ci)**2 for mi, ci in zip(m, c))
    IC = sum(abs(ci)**2 for ci in c)
    EC = sum(nu*abs(mi)*abs(ci)**2 for mi, ci in zip(m, c))
    return JC, IC, EC
nu = 1.7
JC, IC, EC = colour_readings([0, -1], [math.sqrt(0.5)]*2, nu)
say("neutral pair: J_C =", round(JC, 12), " I_C =", round(IC, 12), " 2E_C/nu =", round(2*EC/nu, 12))
say("circuit with sign -e^{2 pi i J_C/s} at J_C=0:", -cmath.exp(0), "(fails: != 1)")
for b in [-3, -2, -1, 0, 1, 2]:
    m = b + 0.5
    say(f"  m={m:+.1f}: translation 2pi -> {cmath.exp(-2j*math.pi*m):.3f}; 4pi -> {cmath.exp(-4j*math.pi*m):.3f};"
        f" time 4pi/nu -> {cmath.exp(-1j*nu*abs(m)*4*math.pi/nu):.3f}; time 2pi/nu (half) -> {cmath.exp(-1j*nu*abs(m)*2*math.pi/nu):.3f}")
rng = np.random.default_rng(7)
bands = [-2, -1, 0, 1]; c = rng.normal(size=4) + 1j*rng.normal(size=4)
JC, IC, EC = colour_readings(bands, c, nu)
def cycle_action(weights, T, K=40000):
    ts = np.linspace(0, T, K+1); tot = 0.0
    for i in range(K):
        a, b = ts[i], ts[i+1]
        ba = np.exp(-1j*np.array(weights)*a)*c; bb = np.exp(-1j*np.array(weights)*b)*c
        bmid = 0.5*(ba+bb)
        tot += -np.imag(np.sum(np.conj(bmid)*(bb-ba)))
    return tot
m = [b+0.5 for b in bands]
say("random wave: J_C, I_C, 2E_C/nu =", round(JC, 6), round(IC, 6), round(2*EC/nu, 6))
say("  action translation 2pi =", round(cycle_action(m, 2*math.pi), 5), " vs 2pi J_C =", round(2*math.pi*JC, 5))
say("  action translation 4pi =", round(cycle_action(m, 4*math.pi), 5), " vs 2pi 2J_C =", round(4*math.pi*JC, 5))
say("  action common phase 2pi =", round(cycle_action([1]*4, 2*math.pi), 5), " vs 2pi I_C =", round(2*math.pi*IC, 5))
say("  action time 4pi/nu =", round(cycle_action([nu*abs(x) for x in m], 4*math.pi/nu), 5), " vs 2pi 2E_C/nu =", round(4*math.pi*EC/nu, 5))
# lowest band one direction: circuit-with-sign differs from the other three at I_C = 2s
for IC1 in [1.0, 2.0, 3.0]:
    JC1 = IC1/2
    sign_ok = abs(-cmath.exp(2j*math.pi*JC1) - 1) < 1e-9
    say(f"lowest band one direction, I_C={IC1}: 2J_C={2*JC1}, 2E_C/nu={IC1}; circuit-with-sign passes: {sign_ok}; others pass: {abs(IC1-round(IC1))<1e-12}")
# neutral pair does not separate I_C from 2E_C/nu; a higher band does
JC, IC, EC = colour_readings([1, -2], [math.sqrt(0.5)]*2, nu)
say("neutral pair on band |m|=3/2: J_C =", JC, " I_C =", IC, " 2E_C/nu =", 2*EC/nu)
JC, IC, EC = colour_readings([0, -1], [math.sqrt(0.25)]*2, nu)
say("neutral pair, each line s/4: 2J_C =", 2*JC, " I_C =", IC, " 2E_C/nu =", 2*EC/nu)

# 5. COLLAPSE-1's 3/4, 1/4 under the joint-trip reading.
say("== 5. CE shares 3/4, 1/4 ==")
parts = [0.75, 0.25]
joint_action = sum(parts)
say("joint action =", joint_action, " passes WholeTurn(1):", abs(cmath.exp(2j*math.pi*joint_action)-1) < 1e-12)
say("parts pass:", [abs(cmath.exp(2j*math.pi*p)-1) < 1e-12 for p in parts])
M = np.diag(parts)
say("rank of observed data diag(3/4,1/4) =", np.linalg.matrix_rank(M), "; FibreData needs one whole of action 1 (trace 1) -> rank 1: impossible")

# 6. COLLAPSE-1's two-unit counterexample.
say("== 6. Two-unit counterexample ==")
c1 = np.array([0.5, math.sqrt(3)/2]); c2 = np.array([0.5, -math.sqrt(3)/2])
say("pair(c1,c2) =", round(float(np.dot(c1, c2)), 12), " actions:", round(float(c1@c1), 12), round(float(c2@c2), 12))
say("c1c1^T + c2c2^T =", np.round(np.outer(c1, c1)+np.outer(c2, c2), 12).tolist())
w, V = np.linalg.eigh(np.diag([0.5, 1.5]))
say("orthogonal decomposition of diag(1/2,3/2): actions =", w.tolist(), " (neither whole: FibreDataOrth fails)")

# 7. The existence reading: unnormalized attenuated sum (AP1 page 7) vs normalized.
say("== 7. Existence reading ==")
for J_ in [0.5, 1/3, 0.25, 1.0]:
    u = cmath.exp(2j*math.pi*J_)
    for rho in [0.9, 0.99, 0.999999]:
        unnorm = 1/(1-rho*u); norm_ = (1-rho)/(1-rho*u)
        say(f"J={J_:.4f} rho={rho}: unnormalized sum={unnorm:.6f} |.|={abs(unnorm):.4f}; normalized={abs(norm_):.2e}")
say("limit rho->1 of unnormalized sum at J=1/2: 1/(1-(-1)) = 0.5 (nonzero); at J=1: diverges")
# attenuation per trip (|u|<1): no J gives unbounded sums
for J_ in [0.5, 1.0]:
    u = 0.98*cmath.exp(2j*math.pi*J_)
    say(f"lossy trip |u|=0.98, J={J_}: partial sums bounded by {1/(1-abs(u)):.1f}; uniform average -> 0 (no J passes)")

import sys
with open(sys.argv[1] if len(sys.argv) > 1 else "recompute_out.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
