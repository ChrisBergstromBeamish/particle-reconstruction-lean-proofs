"""Recompute the FUND-1 witnesses. Run from any directory with Python -I -B."""

from fractions import Fraction as F
from itertools import product
import json
import math
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SAMPLE = (F(1, 3), F(1), F(5, 2))


def readings(units, channel, factor):
    length, time, energy = units
    return energy * time, length / time, factor * units[channel]


def inverse(values, channel, factor):
    action, speed, tagged = values
    length = (tagged / factor, speed * tagged / factor, factor * action * speed / tagged)[channel]
    return length, length / speed, action * speed / length


def check_units():
    inverses = partners = orbits = 0
    omitted = [[0] * 3 for _ in range(3)]
    for units in product(SAMPLE, repeat=3):
        for channel, factor in product(range(3), SAMPLE):
            before = readings(units, channel, factor)
            assert inverse(before, channel, factor) == units
            inverses += 1
            for omit, scale in product(range(3), (F(1, 7), F(2), F(11))):
                target = list(before)
                target[omit] *= scale
                partner = inverse(target, channel, factor)
                assert partner != units and min(partner) > 0
                after = readings(partner, channel, factor)
                assert [i for i in range(3) if after[i] != before[i]] == [omit]
                assert after == tuple(target)
                omitted[channel][omit] += 1
                partners += 1
        length, time, energy = units
        for d in SAMPLE:
            new = (d * length, d * time, energy / d)
            assert readings(new, 0, 1)[:2] == readings(units, 0, 1)[:2]
            assert new[0] == d * length
            orbits += 1
    return dict(exact_inverses=inverses, two_anchor_partners=partners,
                by_channel_then_omitted=omitted, fixed_action_and_speed_orbits=orbits)


def near(a, b):
    assert math.isclose(a, b, rel_tol=2e-12, abs_tol=2e-12), (a, b)


def check_ratios():
    dimensions = ((1, 0, 0), (0, -1, 0), (0, 1, 1), (1, -1, 0), (0, 0, 0))
    checked = missing = 0
    for multipliers, exponents in product(product(SAMPLE, repeat=3), dimensions):
        factor = math.prod(k ** n for k, n in zip(multipliers, exponents))
        for numerator, denominator in ((F(7), F(3)), (F(-2), F(5)), (F(1), F(0))):
            n2, d2 = factor * numerator, factor * denominator
            before = numerator / denominator if denominator else None
            after = n2 / d2 if d2 else None
            assert before == after
            checked += 1
            missing += before is None
    return dict(exact_ratio_comparisons=checked, absent_at_both_points=missing)


def check_modes():
    # One index in each free Form and the zero spin frequency. Gravity uses F = 9/4.
    factors = {"electric": 2 * math.pi, "colour": 1.5, "flavour": 3 * math.pi,
               "spin": math.sqrt(15), "inertia": 2, "gravity": 3,
               "charge_coupling": 4, "spin_zero": 0}
    radius, speed, amp = 3.0, 2.0, complex(3, 4)
    cases = positive_periods = missing_periods = small = registrations = 0
    for factor, multipliers in product(factors.values(), product(SAMPLE, repeat=3)):
        length, time, energy = map(float, multipliers)
        rate = factor * speed / radius
        r2, v2, w2 = length * radius, length / time * speed, rate / time
        b2 = math.sqrt(energy * time) * amp
        near(w2 * w2, v2 * v2 * factor * factor / (r2 * r2))
        near(r2 / length, radius)
        near(w2 * time, rate)
        near(abs(b2) ** 2 / (time * energy), abs(amp) ** 2)
        near(w2 * abs(b2) ** 2 / energy, rate * abs(amp) ** 2)
        if rate:
            near((2 * math.pi / w2) / time, 2 * math.pi / rate)
            # Each channel's dimensional instrument reading keeps its registered factor.
            for c, (original, changed) in enumerate(((radius, r2),
                    (2 * math.pi / rate, 2 * math.pi / w2),
                    (rate * abs(amp) ** 2, w2 * abs(b2) ** 2))):
                near(changed, original * (length, time, energy)[c])
                registrations += 1
            positive_periods += 1
        else:
            assert w2 == 0
            missing_periods += 1
        cases += 1
    for proposed in (1e-12, 0.125, 1, 13, 1e9):
        scale = proposed / (2 * abs(amp) ** 2)
        action = abs(math.sqrt(scale) * amp) ** 2
        assert 0 < action < proposed
        near(action / proposed, 0.5)
        near(action / scale, abs(amp) ** 2)
        small += 1
    return dict(form_cases=cases, positive_periods=positive_periods,
                zero_frequency_cases=missing_periods, tagged_readings=registrations,
                actions_below_proposed_bound=small)


def rank(rows):
    matrix = [[F(x) for x in row] for row in rows]
    n = 0
    for col in range(len(matrix[0])):
        pivot = next((i for i in range(n, len(matrix)) if matrix[i][col]), None)
        if pivot is None:
            continue
        matrix[n], matrix[pivot] = matrix[pivot], matrix[n]
        scale = matrix[n][col]
        matrix[n] = [x / scale for x in matrix[n]]
        for i in range(n + 1, len(matrix)):
            scale = matrix[i][col]
            if scale:
                matrix[i] = [x - scale * y for x, y in zip(matrix[i], matrix[n])]
        n += 1
    return n


def check_pilot():
    source = ROOT / "reports/pilot/P/tables/Constants.json"
    table = json.loads(source.read_text(encoding="utf-8"))
    keys = "LQ vQ αQ κQ sQ aC νC MC LF vF IF ΩS sS aI vI κI C aG vG κG lamG G RE cE κE g η".split()
    rows = [r["row"] for r in table["anchors"] + table["candidates"]]
    matrix = [[r.get(k, 0) for k in keys] for r in rows]
    baseline, complete = rank(matrix[:3]), rank(matrix)
    assert (baseline, complete) == (3, 27)
    omitted = [rank(matrix[:i] + matrix[i+1:]) for i in range(3, len(rows))]
    assert omitted == [26] * 24
    constraints = [r["row"] for r in table["constraints"]]
    free = [k for k in keys if k not in ("κQ", "sQ", "G")]
    pivot = {k: F(i-12, 4) for i, k in enumerate(keys)}

    def forward(r, p):
        return sum(exponent * p[k] for k, exponent in r.items())

    for k in free:
        block = ("vF", "LF") if k in ("vF", "LF") else (k,)
        partner = {j: v + (F(7, 3) if j in block else 0) for j, v in pivot.items()}
        assert partner[k] != pivot[k]
        for row in rows[:3] + constraints:
            assert forward(row, partner) == forward(row, pivot)
        assert partner["vF"] - partner["LF"] == pivot["vF"] - pivot["LF"]
    return dict(historical_rank=baseline, full_rank=complete, rank_without_each_candidate=omitted,
                constant_partners=free)


def check_frozen():
    census = json.loads((ROOT / "quarks/reports/observations.json").read_text(encoding="utf-8"))
    bounds = {r["id"]: r["value"][1:-1].split(",") for r in census["rows"]
              if r["id"].startswith("WINDOW-")}
    gaps = {"K": 1, "D": 2, "Bd": 96, "Bs": 3358}
    beats = {}
    for name, gap in gaps.items():
        lower, upper = map(F, bounds["WINDOW-" + name])
        rate = gap * F(529, 100)
        assert lower <= rate <= upper
        beats[name] = str(rate)
    for c in (0.125, 1, 3.5, 299792458):
        log_c, log_l = math.log(c), math.log(3)
        v2, l2 = log_c + math.log(2), log_l + math.log(2)
        near(math.exp(v2), 2 * c)
        near(v2 - l2, log_c - log_l)
    return dict(individual_beat_rates_rad_per_ns=beats, same_C_double_speed_pairs=4)


if __name__ == "__main__":
    report = {"unit": "FUND-1", "status": "PASS", "units": check_units(), "ratios": check_ratios(),
              "modes": check_modes(), "pilot": check_pilot(), "frozen": check_frozen(),
              "scope": "Arithmetic witnesses and matrix ranks. Universal claims are checked in Lean."}
    (HERE / "numeric.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n",
                                       encoding="utf-8")
    print("FUND-1 numeric PASS.")
