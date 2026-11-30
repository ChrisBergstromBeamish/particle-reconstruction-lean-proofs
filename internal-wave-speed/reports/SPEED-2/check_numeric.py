"""Recompute the SPEED-2 examples in the writable project, using only the frozen ledger."""

import json
import math
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SCALES = (F(1, 5), F(1), F(7, 3), F(13))


def check_modes():
    # The two line indices, twisted loop, both spin cases, inertia, tide and free receiver.
    factors = {
        "electric n=2": 2 * math.pi, "colour k=-2": 1.5,
        "flavour n=3": 3 * math.pi, "spin degree=0": 0, "spin degree=1": math.sqrt(3),
        "inertia n=4": 4, "gravity n=2 F=9/4": 3, "charge coupling n=2": 2,
    }
    ruler, tick = 10, 2
    C = ruler / tick
    radius, speed = 7, 2 * C
    for factor in factors.values():
        frequency = factor * speed / radius
        for scale in SCALES:
            L, T = float(scale) * ruler, float(scale) * tick
            radius_number = radius / L
            frequency_number = factor * (speed / (L / T)) / radius_number
            assert math.isclose(frequency_number / T, frequency, rel_tol=2e-15)
            assert math.isclose(frequency_number * radius_number, factor * speed / C,
                                rel_tol=2e-15)
    return {"indices": list(factors), "ruler_tick_changes": len(factors) * len(SCALES),
            "internal_speed_in_C_units": 2}


def check_observations():
    with (ROOT / "quarks/reports/observations.json").open(encoding="utf-8") as stream:
        rows = json.load(stream)["rows"]
    observed = {row["id"]: row for row in rows if row["series"] == "WINDOWS"}
    gaps = {"K": 1, "D": 2, "Bd": 96, "Bs": 3358}
    spacing = F(529, 100)
    readbacks = {}
    for system, gap in gaps.items():
        row = observed["WINDOW-" + system]
        assert row["label"] == "IMPORT" and row["units"] == "rad/ns"
        lo, hi = map(F, json.loads(row["value"], parse_float=Decimal))
        assert lo <= gap * spacing <= hi
        for scale in SCALES:
            for d in (0, gap, 2 * gap):
                new_rate = d * (scale * spacing)
                assert new_rate / scale == d * spacing
                assert (scale * lo <= new_rate <= scale * hi) == (lo <= d * spacing <= hi)
        readbacks[system] = str(gap * spacing)
    # A populated energy row exercises the general statement beyond edition 1's empty totals.
    energies, ownership, binding = (2, 9, 4), (1, 0, 1), F(-1, 3)
    total = sum(a * e for a, e in zip(ownership, energies)) + binding
    for scale in SCALES:
        new_total = sum(a * (scale * e) for a, e in zip(ownership, energies)) + scale * binding
        assert new_total / scale == total
    return {"edition": 1, "frozen_beat_rates_rad_per_ns_exact": readbacks,
            "window_comparisons": len(gaps) * len(SCALES) * 3,
            "synthetic_total_readbacks": len(SCALES)}


def check_inertia():
    C, E = F(11, 3), F(7, 5)
    for n in range(1, 65):
        q = F(2 * n, n * n + 1)
        for direction in (-1, 1):
            b = direction * F(n * n - 1, n * n + 1)
            V, H = b * C, E / q
            p = E * V / (C**2 * q)
            assert abs(b) < 1 and q**2 == 1 - b**2 and H * q == E
            assert H**2 == E**2 + (C * p)**2 and V == C**2 * p / H
            if n > 1:
                # Positive root of 1-q², checked by exact squaring.
                assert (abs(V) / C)**2 == 1 - q**2 and abs(V) > 0
    bounds = [1, 10, 100, 1000]
    examples = {}
    for bound in bounds:
        n = 2 * (bound + 1)
        q = F(2 * n, n * n + 1)
        b = F(n * n - 1, n * n + 1)
        assert q**2 + b**2 == 1 and 1 / q > bound
        examples[str(bound)] = {"abs_beta": str(b), "H_over_E": str(1 / q)}
    for b in (F(-2), F(-1), F(1), F(2)):
        radicand = 1 - b**2
        assert radicand < 0 or (radicand == 0 and E > 0)
    return {"exact_signed_clock_energy_momentum_cases": 128, "excluded_boundary_or_exterior": 4,
            "approaches_exceeding_each_energy_ratio": examples}


def check_photon():
    C = F(11, 3)
    limit_errors = []
    for direction in (-1, 1):
        p = direction * F(5, 7)
        Hray = C * abs(p)
        assert Hray > 0 and Hray**2 - (C * p)**2 == 0
        errors = []
        for n in (2, 10, 100, 1000):
            E = Hray / n
            H = math.hypot(float(E), float(C * p))
            beta = float(C * p) / H
            errors.append(abs(direction - beta))
        assert all(a > b for a, b in zip(errors, errors[1:])) and errors[-1] < 5.1e-7
        limit_errors.append(errors[-1])
        # Every secant within a directed half-line has the exact PH derivative.
        for k in range(1, 33):
            k1, k2 = direction * F(k, 3), direction * F(k + 1, 3)
            V = (C * abs(k2) - C * abs(k1)) / (k2 - k1)
            assert V / C == direction
    return {"exact_directed_secants": 64, "fixed_nonzero_momentum_limits": 2,
            "abs_beta_errors_at_E_over_C_abs_p_one_thousandth": limit_errors}


def check_anchors():
    cases = 0
    for action in (F(1), F(7, 4)):
        for C in (F(1, 2), F(1), F(11, 3)):
            for size in SCALES:
                time, energy = size / C, action * C / size
                assert energy * time == action and size / time == C
                for f in (F(1), F(3, 2), F(5)):
                    readings = f * size, f * time, f * energy
                    inverses = readings[0] / f, C * readings[1] / f, f * action * C / readings[2]
                    assert inverses == (size, size, size)
                    for b in (F(-1), F(0), F(3, 5), F(1)):
                        assert (b * C) / (size / time) == b
                    cases += len(inverses)
    return {"exact_vibration_inverses": cases, "channels": ["size", "time", "energy"]}


def main():
    report = {"unit": "SPEED-2", "status": "PASS", "modes": check_modes(),
              "frozen_observations": check_observations(), "finite_energy": check_inertia(),
              "photon": check_photon(), "units": check_anchors(),
              "interpretation": "Dimensionless examples and frozen evaluated windows. "
                                "No new physical anchor or GR input."}
    (HERE / "numeric.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("SPEED-2 numeric PASS: 32 mode cases, 48 window comparisons, 128 finite-energy states, "
          "64 optical secants, both fixed-momentum limits and 216 vibration inverses.")


if __name__ == "__main__":
    main()
