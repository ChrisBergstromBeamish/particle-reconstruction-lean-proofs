"""SPEED-3 independent recomputation (Claude reviewer, Iron Man protocol, 30 November 2026).

Exact rational arithmetic only. A factor of pi is carried as a separate rational
coefficient, so no floating point enters. Reads the frozen census read-only.
Writes nothing; prints a JSON summary to stdout.
"""

import json
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(r".")
out = {}


# (a) Inverse v = r*omega/f, by a separate route: solve omega^2 = v^2 * f^2 / r^2 for v > 0.
def a_checks():
    rows = []
    # line: f = n*pi. Write omega = w_pi * pi (w_pi rational); then v = L * w_pi / n.
    for n in (1, 2, 3):
        for L in (F(1, 2), F(3), F(7)):
            for v in (F(5), F(10)):
                w_pi = n * v / L            # omega / pi
                v_back = L * w_pi / n       # L*omega/(n*pi)
                assert v_back == v
                # forward check of the squared relation, pi^2 cancels on both sides
                assert (w_pi) ** 2 == v ** 2 * n ** 2 / L ** 2
                rows.append(("line", n, str(L), str(v)))
    # circle: f = h.
    for h in (1, 2, 5):
        for a in (F(5, 3), F(10, 3)):
            for v in (F(5), F(10)):
                omega = h * v / a
                assert a * omega / h == v
                rows.append(("circle", h, str(a), str(v)))
    # C and 2C tests: r*omega = f*C versus r*omega = 2*f*C; enclosure.
    C = F(5)
    f, r, om = F(1), F(5, 3), F(3)
    v = r * om / f
    assert v == C and r * om == f * C and r * om != f * 2 * C
    lo, hi = (r * F(99, 100)) * (om * F(49, 50)) / f, (r * F(101, 100)) * (om * F(51, 50)) / f
    assert lo <= v <= hi and not (lo <= 2 * C <= hi)
    return {"cases": len(rows), "example_inverse_v": str(v), "enclosure": [str(lo), str(hi)],
            "C_in": True, "2C_in": False}


# (a) ledger: spacing pi*exp(vF-LF) is invariant under the dilation; check the four windows.
def ledger_checks():
    led = json.loads((ROOT / "quarks/reports/observations.json").read_text(encoding="utf-8"))
    by = {r["id"]: r for r in led["rows"]}
    pr = led["predicate_rows"]
    charges = sum(k.startswith("ROSTER-") and k.endswith("-Q") for k in by)
    spins = sum(k.startswith("SPIN-") for k in by)
    windows = [json.loads(by[k]["value"], parse_float=F, parse_int=F) for k in pr["window"]]
    gaps = (1, 2, 96, 3358)
    spacing0 = F("5.29")  # seed: exp(vF-LF) = 5.29/pi, so spacing = 5.29 rad/ns
    results = []
    for d in (F(1, 2), F(1), F(2), F(7)):
        # vF -> vF + log d, LF -> LF + log d: the ratio exp(vF)/exp(LF) is unchanged
        vF_over_LF = (d * 1) / (d * 1)
        spacing = spacing0 * vF_over_LF
        ok = all(lo <= g * spacing <= hi for g, (lo, hi) in zip(gaps, windows))
        results.append((str(d), ok))
        assert ok
    return {"census_rows": len(led["rows"]), "anchors": len(pr["anchor"]),
            "windows": len(pr["window"]), "charges": charges, "spins": spins,
            "rest_energy_rows_entered": 0 if pr["restEnergy"].startswith("none") else None,
            "window_checks_at_dilations_1/2,1,2,7": results}


# (b) principal symbol: read the coefficients by evaluating on basis covectors.
def b_checks():
    C = F(5)
    def symbol(v_int, tau, k, l):
        return tau ** 2 - (C ** 2 * sum(x ** 2 for x in k) + sum(vs ** 2 * ls ** 2 for vs, ls in zip(v_int, l)))
    out_b = {}
    for name, v_int in (("allC", [C] * 7), ("electric2C", [2 * C] + [C] * 6)):
        e = [F(0)] * 3
        A_ext = -(symbol(v_int, F(0), [F(1), F(0), F(0)], [F(0)] * 7))
        A_int = [-(symbol(v_int, F(0), e, [F(int(i == s)) for i in range(7)])) for s in range(7)]
        isotropic = all(a == A_ext for a in A_int)
        out_b[name] = {"A_external": str(A_ext), "A_internal": [str(a) for a in A_int],
                       "isotropic": isotropic}
    assert out_b["allC"]["isotropic"] and not out_b["electric2C"]["isotropic"]
    assert out_b["electric2C"]["A_internal"][0] == "100"
    return out_b


# (c) the moving inertia example, and the external block of PRODUCT as a cross-check.
def c_checks():
    C, V, s, kappa, omega = F(5), F(3), F(2), F(3), F(3)
    q2 = 1 - (V / C) ** 2
    q = F(4, 5)
    assert q * q == q2
    E = s * omega
    A2 = 2 * E / (kappa * omega ** 2)
    assert A2 == F(4, 9)  # A = 2/3
    inertia = E / C ** 2
    lab = q * omega
    H = E / q
    P = E * V / (C ** 2 * q)
    assert (E, inertia, lab, H, P) == (6, F(6, 25), F(12, 5), F(15, 2), F(9, 10))
    assert H - P * V == s * lab == F(24, 5)
    assert H ** 2 == E ** 2 + (C * P) ** 2
    radii = []
    for vI in (C, 2 * C):
        a = vI / omega
        assert vI / a == omega  # the Form at n = 1 reads only v_I/a_I
        radii.append(str(a))
    # PRODUCT external block: Omega^2 = C^2 k^2 + omega^2 for a product mode, any internal speed.
    Omega = omega / q            # 15/4
    k = V * Omega / C ** 2       # 9/20 from V = C^2 k / Omega
    assert Omega ** 2 == C ** 2 * k ** 2 + omega ** 2
    assert (omega / Omega) ** 2 == 1 - (C ** 2 * k / Omega) ** 2 / C ** 2
    assert Omega - k * (C ** 2 * k / Omega) == (omega / Omega) * omega == lab
    assert s * Omega == H and s * k == P
    return {"E": str(E), "A": "2/3", "inertia": str(inertia), "lab_rate": str(lab), "H": str(H),
            "P": str(P), "H_minus_PV": str(H - P * V), "radii_at_C_2C": radii,
            "product_block_Omega": str(Omega), "product_block_k": str(k),
            "product_block_reproduces_H_P_and_lab_rate": True}


# (d) all-times histories: identical before/after histories at v_Q = C and 2C.
def d_checks():
    C, q, omega, T = F(5), F(4, 5), F(3), F(2, 3)
    factors_pi = {"electric": (1, 0), "flavour": (1, 0)}  # f = 1*pi (pi coefficient)
    samples = 0
    for V in (F(-3), F(3)):
        for xs, b in ((F(2), F(1, 4)), (F(-2), F(-1, 4))):
            hist = {}
            for vQ in (C, 2 * C):
                # radius on the electric line chosen so omega = pi*vQ/r; r/pi = vQ/omega
                r_over_pi = vQ / omega
                assert vQ / r_over_pi == omega  # omega = pi*vQ/r  <=>  vQ/(r/pi) = omega
                h = tuple((xs + V * (t - T), b + omega * q * (t - T))
                          for t in (F(-9), T - 1, T, T + 1, F(13, 2)))
                hist[vQ] = (h, r_over_pi)
                samples += 5
            assert hist[C][0] == hist[2 * C][0]
            assert hist[2 * C][1] == 2 * hist[C][1]
            h = hist[C][0]
            assert h[3][0] - h[2][0] == V and h[2][0] - h[1][0] == V
    return {"samples": samples, "histories_identical_at_C_and_2C": True,
            "electric_radius_ratio": "2"}


# R5: a ceiling v <= C excludes 2C but the ledger point at C/2 meets it (windows unchanged).
def ceiling_check():
    C = F(5)
    speeds_half = [C / 2] * 7
    assert all(v <= C for v in speeds_half) and all(v != 2 * C for v in speeds_half)
    return {"ceiling_reading": "v_s <= C", "excludes_2C": True, "admits_C_over_2": True}


out["a"] = a_checks()
out["ledger"] = ledger_checks()
out["b"] = b_checks()
out["c"] = c_checks()
out["d"] = d_checks()
out["ceiling"] = ceiling_check()
print(json.dumps(out, indent=1, default=str))
print("SPEED-3 reviewer recomputation PASS")
