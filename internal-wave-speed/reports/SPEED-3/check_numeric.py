"""SPEED-3 worked examples in fixed example rulers and ticks, plus the frozen row census."""

import json
import math
from fractions import Fraction as F
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SPACES = ("electric", "colour", "flavour", "spin", "inertia", "gravCoupling", "chargeCoupling")
FIRST = (math.pi, 0.5, math.pi, math.sqrt(3), 1, 1, 1)


def close(a, b):
    return math.isclose(a, b, rel_tol=2e-14, abs_tol=2e-14)


def measurement():
    cases = 0
    for geometry in ("line", "periodic circle", "signed seam"):
        for n in (1, 2, 4):
            f = {"line": n * math.pi, "periodic circle": n, "signed seam": n - 0.5}[geometry]
            f2 = {"line": (n + 1) * math.pi, "periodic circle": n + 1, "signed seam": n + 0.5}[geometry]
            for radius in (0.5, 3, 7):
                for speed in (2.5, 5, 10):
                    omega = f * speed / radius
                    inverse = radius * omega / f
                    assert close(inverse, speed)
                    assert close(f2 * inverse / radius, f2 * speed / radius)
                    low = radius * 0.99 * omega * 0.98 / f
                    high = radius * 1.01 * omega * 1.02 / f
                    assert low <= speed <= high
                    assert not (low <= 5 <= high and low <= 10 <= high)
                    cases += 1
    return {"tagged_mode_cases": cases, "size_relative_half_width": "1/100",
            "rate_relative_half_width": "1/50", "held_out_comparison": "next harmonic in the same example"}


def edition():
    ledger = json.loads((ROOT / "quarks/reports/observations.json").read_text(encoding="utf-8"))
    by_id = {row["id"]: row for row in ledger["rows"]}
    active = ledger["predicate_rows"]
    assert set(active) == {"anchor", "window", "charge", "spin", "restEnergy"}
    assert active["anchor"] == ["ANCHOR-oil", "ANCHOR-voltage", "ANCHOR-torsion"]
    assert active["window"] == ["WINDOW-K", "WINDOW-D", "WINDOW-Bd", "WINDOW-Bs"]
    assert all(key in by_id for key in active["anchor"] + active["window"])
    charge_rows = sum(key.startswith("ROSTER-") and key.endswith("-Q") for key in by_id)
    spin_rows = sum(key.startswith("SPIN-") for key in by_id)
    assert charge_rows == 41 and spin_rows == 5
    assert active["restEnergy"].startswith("none in edition 1")
    assert len(ledger["rows"]) == sum(ledger["counts"].values())
    # The witnesses hold v_F/L_F and each individual integer gap fixed.
    gaps = (1, 2, 96, 3358)
    windows = []
    for key in active["window"]:
        row = by_id[key]
        assert (row["label"], row["class"], row["units"]) == ("IMPORT", "evaluated", "rad/ns")
        windows.append(json.loads(row["value"], parse_float=F, parse_int=F))
    for factor in (F(1), F(2)):
        speed = factor * 5
        length_over_pi = factor * 5 / F("5.29")
        for gap, (low, high) in zip(gaps, windows):
            assert low <= gap * speed / length_over_pi <= high
    return {"census_rows": len(ledger["rows"]), "historical_anchors": len(active["anchor"]),
            "evaluated_beat_windows": len(active["window"]), "whole_charges": charge_rows,
            "whole_spins": spin_rows, "entered_rest_energies": 0,
            "window_checks_at_two_geometries": 8}


def principal_part():
    c = F(5)
    common = (c,) * 10
    mixed = list(common)
    mixed[3] = 2 * c  # first internal block, electric
    vectors = [tuple(F(i == j) for i in range(10)) for j in range(10)]
    vectors += [tuple(F(i - 4, 3) for i in range(10)), (F(0),) * 10]
    symbol_checks = 0
    for tau in (F(0), F(2, 3)):
        for k in vectors:
            isotropic = tau**2 - c**2 * sum(x**2 for x in k)
            first = tau**2 - sum((v * x)**2 for v, x in zip(common, k))
            other = tau**2 - sum((v * x)**2 for v, x in zip(mixed, k))
            assert first == isotropic and first - other == 3 * c**2 * k[3]**2
            symbol_checks += 1
    for speeds in (common[3:], mixed[3:]):
        for v, f in zip(speeds, FIRST):
            radius = v
            assert close(f**2, v**2 * f**2 / radius**2)
    return {"product_symbol_tests": symbol_checks, "individual_forms": 14, "C": str(c),
            "external_axis_coefficient": "25", "mixed_electric_axis_coefficient": "100"}


def moving_inertia():
    cases = 0
    example = None
    for c in (F(1), F(5), F(7, 2)):
        for beta, q in ((F(0), F(1)), (F(3, 5), F(4, 5)), (F(-3, 5), F(4, 5)),
                        (F(12, 13), F(5, 13))):
            velocity = beta * c
            assert q**2 == 1 - (velocity / c)**2
            for action, omega, kappa in ((F(2), F(3), F(3)), (F(3, 2), F(7, 3), F(2))):
                energy = action * omega
                amp2 = 2 * action / (kappa * omega)
                states = []
                for speed in (c, 2 * c, F(7, 5) * c):
                    radius = speed / omega
                    own = speed / radius
                    rest = kappa * own**2 * amp2 / 2
                    lab, moving = q * own, rest / q
                    momentum = rest * velocity / (c**2 * q)
                    assert rest == energy and rest / own == action
                    assert moving**2 == rest**2 + (c * momentum)**2
                    assert velocity == c**2 * momentum / moving
                    assert moving - momentum * velocity == action * lab
                    for remainder in (F(0), F(2), -rest / 3):
                        total = rest + remainder
                        assert total / q - total * velocity**2 / (c**2 * q) == action * lab + remainder * q
                    states.append((own, amp2, lab, rest, rest / c**2, moving, momentum, q))
                    cases += 1
                assert len(set(states)) == 1
                if (c, velocity, action, omega) == (5, 3, 2, 3):
                    own, amp2, lab, rest, response, moving, momentum, clock = states[0]
                    amplitude = F(2, 3)
                    assert amplitude**2 == amp2
                    example = {"C": str(c), "V": str(velocity), "q": str(clock), "s": str(action),
                               "kappa": str(kappa), "omega": str(own), "amplitude": str(amplitude),
                               "radii_at_C_and_2C": [str(c / own), str(2 * c / own)],
                               "lab_rate": str(lab), "rest_energy": str(rest), "inertia": str(response),
                               "H": str(moving), "P": str(momentum), "H_minus_PV": str(moving - momentum * velocity)}
    assert example is not None
    return {"moving_states": cases, "whole_centre_accounts": 3 * cases,
            "example": example}


def collapse_histories():
    c, q, omega, event_time = F(5), F(4, 5), F(3), F(2, 3)
    times = (F(-9), event_time - 1, event_time, event_time + 1, F(13, 2))
    samples = 0
    for velocity in (F(-3), F(3)):
        for sign in (-1, 1):  # one shared supported choice for the centre and all phases
            centre0, phase0 = F(2 * sign), F(sign, 4)
            for electric_speed in (c, 2 * c):
                for s, f in zip(SPACES, FIRST):
                    speed = electric_speed if s == "electric" else c
                    radius = f * speed / omega
                    assert close(f * speed / radius, omega)
                    for t in times:
                        before_x = centre0 - 1 + velocity * (t - event_time)
                        before_phase = phase0 - 1 + omega * q * (t - event_time)
                        after_x = centre0 + (before_x - (centre0 - 1))
                        after_phase = phase0 + (before_phase - (phase0 - 1))
                        assert after_x == centre0 + velocity * (t - event_time) == before_x + 1
                        assert after_phase == phase0 + omega * q * (t - event_time) == before_phase + 1
                        samples += 1
    return {"sector_time_samples": samples, "joint_outcomes": 2, "times_per_event": len(times),
            "external_velocities": ["-3", "3"], "common_lab_rate": "12/5",
            "unchanged_quantity": "entire post-event centre and sector phase histories across the two geometries"}


def main():
    result = {"unit": "SPEED-3", "status": "PASS",
              "domain": "Illustrative metric length and clock units. Synthetic inputs, except for the cited census and evaluated windows.",
              "arithmetic": "Exact rational for ledger beats, symbols, moving states and histories. Angular factors use binary64 with relative and absolute tolerance 2e-14.",
              "measurement": measurement(), "edition1": edition(), "product": principal_part(),
              "inertia": moving_inertia(), "collapse": collapse_histories()}
    (HERE / "numeric.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n",
                                      encoding="utf-8", newline="\n")
    print("SPEED-3 numeric PASS")
    for key in ("measurement", "edition1", "product", "inertia", "collapse"):
        print(f"{key}: {result[key]}")


if __name__ == "__main__":
    main()
