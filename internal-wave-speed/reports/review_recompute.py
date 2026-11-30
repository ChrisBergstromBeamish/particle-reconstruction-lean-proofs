"""Independent recomputation for the SPEED-1 review (reviewer's own script).

Inputs: SI defining constants and the frozen PDG 2026 bundle III-pat (path as argv[1]).
Nothing is imported from the producer's check_numeric.py.
"""
import math
import re
import sys
from fractions import Fraction

bundle = sys.argv[1]

# SI defining constants (exact)
h = 6.62607015e-34
e = 1.602176634e-19
c = 299792458.0
hbar = h / (2 * math.pi)
MeV = 1e6 * e
hbar_c_MeV_fm = hbar * c / MeV * 1e15
print("hbar c [MeV fm] =", repr(hbar_c_MeV_fm))

# --- electric line, modern s_Q = hbar ---
line_1MeV_fm = math.pi * hbar_c_MeV_fm
print("line at 1 MeV, s_Q=hbar [fm] =", repr(line_1MeV_fm))
D = {"e": 0.51099895069, "mu": 105.6583755, "tau": 1776.93, "p": 938.27208943}
sig = {"e": 1.6e-10, "mu": 2.3e-6, "tau": 0.09, "p": 2.9e-7}
for k, v in D.items():
    L = line_1MeV_fm / v
    print(f"electric bound {k}: {L!r} fm = {L*1e-15!r} m ; lin. unc {line_1MeV_fm*sig[k]/v**2!r} fm")

# --- electric rate bound without SPEED-C or RP2: v_Q/L_Q <= D/(pi s_Q) ---
hbar_MeV_s = hbar / MeV
print("omega_1 max for electron (rad/s), s_Q=hbar:", repr(D["e"] / hbar_MeV_s))
print("v_Q/L_Q max for electron (1/s), s_Q=hbar:", repr(D["e"] / (math.pi * hbar_MeV_s)))

# --- historical Millikan reduction ---
Delta_statC = 4.774e-10
S_Na = 4.128e-15  # V s
sQ_erg_s = Delta_statC * S_Na / (600 * math.pi)   # statC * V s / 300 = erg s
sQ_hist = sQ_erg_s * 1e-7
print("historical s_Q [J s] (Millikan's 300 V/statV) =", repr(sQ_hist))
# with the exact statvolt conversion instead of 300
statC_in_C = 1 / (10 * c * 100)  # 1 statC = 1/(10 c[cm/s]) C
sQ_exact = Delta_statC * statC_in_C * S_Na / (2 * math.pi)
print("historical s_Q [J s] with exact statC conversion =", repr(sQ_exact), " ratio", sQ_exact / sQ_hist)
L_hist_1MeV_fm = math.pi * sQ_hist * c / MeV * 1e15
print("historical line at 1 MeV [fm] =", repr(L_hist_1MeV_fm))
print("historical electron bound [fm] =", repr(L_hist_1MeV_fm / D["e"]))
print("fractional unc oil, slope:", 0.009 / 4.774, 0.005)

# --- per-MeV coefficients ---
print("colour common phase / double circuit hbar c/2 per MeV [fm]:", repr(hbar_c_MeV_fm / 2))
print("periodic circle (inertia, GC zero tide, EC) per MeV [fm]:", repr(hbar_c_MeV_fm))
print("doublet sqrt3 hbar c per MeV [fm]:", repr(math.sqrt(3) * hbar_c_MeV_fm))
print("proton doublet [fm] (s_S/hbar):", repr(math.sqrt(3) * hbar_c_MeV_fm / D["p"]))
print("electron doublet [fm] (s_S/hbar):", repr(math.sqrt(3) * hbar_c_MeV_fm / D["e"]))
print("Higgs inertia example [fm] per |m| s_I/hbar:", repr(hbar_c_MeV_fm / 125130.0))

# --- spin from tritium effective limit ---
for name, U_eV in [("S066MAE", 0.45), ("S066MNE", 27.0), ("S066MNM", 0.19e6), ("S066MNT", 18.2e6)]:
    a = math.sqrt(3) * hbar_c_MeV_fm / (U_eV * 1e-6)  # fm
    print(f"spin bound {name}: {a!r} fm = {a*1e-15!r} m (s_S/hbar)")
print("spin rate bound s_S*Omega_S < U/sqrt3 [eV] for tritium:", repr(0.45 / math.sqrt(3)))

# --- flavour windows: exact maximum spacing by search over integer gaps ---
W = {"K": (Fraction(5284, 1000), Fraction(5302, 1000)),
     "D": (Fraction(881, 100), Fraction(1113, 100)),
     "Bd": (Fraction(5049, 10), Fraction(5087, 10)),
     "Bs": (Fraction(17760), Fraction(17772))}
# candidate maxima: every passing set is a union of intervals; the max is an upper endpoint u/d of some window
best = None
cands = []
for name, (lo, hi) in W.items():
    for d in range(1, 5000):
        om = hi / d
        if om > Fraction(5302, 1000):
            continue
        ok = True
        gaps = {}
        for n2, (l2, u2) in W.items():
            # exists d2 >= 1 with l2 <= d2*om <= u2
            d2 = math.ceil(l2 / om)
            if d2 < 1:
                d2 = 1
            if d2 * om <= u2:
                gaps[n2] = d2
            else:
                ok = False
                break
        if ok:
            cands.append((om, name, d, gaps))
cands.sort(reverse=True)
om_max, nm, dd, gaps = cands[0]
print("flavour max spacing:", om_max, float(om_max), "set by", nm, "gap", dd, "gaps", gaps)
print("5087/960 equal:", om_max == Fraction(5087, 960))
c_m_per_ns = c * 1e-9
LF = math.pi * c_m_per_ns / float(om_max)
print("L_F min [m] =", repr(LF))
# check the claimed k=1 piece [5.284, 5087/960] passes at its left end and that (5087/960, 5.302] fails
def passes(om):
    for n2, (l2, u2) in W.items():
        d2 = max(1, math.ceil(l2 / om))
        if not d2 * om <= u2:
            return False
    return True
print("passes 5.284:", passes(Fraction(5284, 1000)), " passes 5.2995:", passes(Fraction(52995, 10000)), " passes 5.29:", passes(Fraction(529, 100)))
# witness gaps at 5.29
print("witness rates at 5.29:", [g * 5.29 for g in (1, 2, 96, 3358)])
# check k=2 interval fully passes on a fine grid
bad = [x for x in [Fraction(5284, 2000) + Fraction(i, 200000) for i in range(0, 1801)] if not passes(x)]
print("k=2 interval failures on grid:", len(bad))

# --- neutrino witness triples ---
dm21 = 7.60e-5
dm32_NO = 0.002445
dm32_IO = -0.00252
m1 = 0.01
m2 = math.sqrt(m1**2 + dm21)
m3 = math.sqrt(m2**2 + dm32_NO)
print("NO triple:", m1, m2, m3)
m3i = 0.01
m2i = math.sqrt(m3i**2 - dm32_IO)
m1i = math.sqrt(m2i**2 - dm21)
print("IO triple:", m1i, m2i, m3i)
aS_m = 1e-4
floor_eV = math.sqrt(3) * hbar_c_MeV_fm * 1e-15 / aS_m * 1e6
print("doublet floor at a_S=100 um [eV]:", repr(floor_eV))

# --- witness electric length and electron residual ---
LQ_w = 4852.62047
cost_e = line_1MeV_fm / LQ_w
cost_s = math.sqrt(3) * hbar_c_MeV_fm / (aS_m * 1e15)
print("electron residual at witness [MeV]:", repr(D["e"] - cost_e - cost_s), " LQ_w/1213.155 =", LQ_w / (line_1MeV_fm / D["e"]))

# --- charged point entries: largest |q|/D ---
def parse_table(path, has_name):
    rows = []
    for line in open(path, encoding="utf-8"):
        if not line.startswith("|") or line.startswith("|---") or "Listing name" in line:
            continue
        cells = [x.strip() for x in line.strip().strip("|").split("|")]
        if has_name:
            entry, lname, charge, rest = cells[1], cells[2], cells[4], cells[12]
        else:
            entry, lname, charge, rest = cells[0], cells[1], cells[3], cells[10]
        rows.append((entry, lname, charge, rest))
    return rows

pt = re.compile(r"^\(?\s*([0-9]*\.?[0-9]+)\s*(?:\+-|\+[0-9.]+-[0-9.]+|\s\+-)\s*([0-9.]+)?\)?\s*(?:E([-+]?[0-9]+))?\s*(eV|keV|MeV|GeV|TeV)\s*\[([A-Z0-9]+);\s*([A-Z]+)\]")
scale = {"eV": 1e-6, "keV": 1e-3, "MeV": 1.0, "GeV": 1e3, "TeV": 1e6}
for fname, has_name in [("particles_summary.md", True), ("all_particles_2026.md", False)]:
    rows = parse_table(bundle + "/" + fname, has_name)
    pts = []
    for entry, lname, charge, rest in rows:
        if entry.startswith("Q"):
            continue
        m = re.match(r"^\(?([0-9]*\.?[0-9]+)\s*\+-\s*([0-9.]+)\)?(?:E([-+]?[0-9]+))?\s*(eV|keV|MeV|GeV|TeV)\s*\[([^;\]]+);\s*([A-Z]+)\]", rest)
        if m:
            val = float(m.group(1)) * (10 ** int(m.group(3)) if m.group(3) else 1) * scale[m.group(4)]
            try:
                q = float(Fraction(charge.replace("+", "")))
            except Exception:
                q = None
            pts.append((entry, lname, q, val, m.group(6)))
    charged = [p for p in pts if p[2] not in (None, 0.0)]
    best = max(charged, key=lambda p: abs(p[2]) / p[3])
    lightest = min(charged, key=lambda p: p[3])
    print(fname, "point rows parsed:", len(pts), "distinct:", len(set(round(p[3], 12) for p in pts)),
          "| largest |q|/D:", best[:4], "| lightest charged:", lightest[:4])
    # least residual over all point rows at the witness sizes (electric |q| cost + doublet for half-integer J not tracked; electric only)
    worst = min(pts, key=lambda p: p[3] - abs(p[2] or 0) * cost_e)
    print("   least residual after electric cost:", worst[:4], worst[3] - abs(worst[2] or 0) * cost_e)
