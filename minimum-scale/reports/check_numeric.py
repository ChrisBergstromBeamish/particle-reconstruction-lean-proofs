"""Reproduce the two v1.0 displacement checks and the MIN-1 scale inverses."""
import json
import math
import re
from fractions import Fraction
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
SEED = 20261128


def sine_overlap(shift, width):
    ratio = abs(shift) / width
    if ratio >= 1:
        return 0.0
    return (1 - ratio) * math.cos(math.pi * ratio) + math.sin(math.pi * ratio) / math.pi


def geometric():
    nodes, weights = np.polynomial.legendre.leggauss(160)

    def integrate(fun, lo, hi):
        x = (hi - lo) * nodes / 2 + (hi + lo) / 2
        return (hi - lo) * float(weights @ fun(x)) / 2

    width = 2.3
    norm = integrate(lambda x: 2 / width * np.sin(math.pi * x / width) ** 2, 0, width)
    gradient = integrate(
        lambda x: 2 / width * (math.pi / width * np.cos(math.pi * x / width)) ** 2, 0, width
    )
    differences = []
    for shift in np.linspace(0, width, 121):
        direct = integrate(
            lambda x: 2 / width * np.sin(math.pi * x / width)
            * np.sin(math.pi * (x - shift) / width), shift, width
        )
        differences.append(abs(direct - sine_overlap(shift, width)))

    widths = np.array([0.8, 1.1, 1.7, 2.3])
    tensor = np.diag((math.pi / widths) ** 2)
    rng = np.random.default_rng(SEED)
    violation = covariance = reversal = 0.0
    transformed = 0

    def overlap(a, lengths):
        return math.prod(sine_overlap(x, w) for x, w in zip(a, lengths))

    for _ in range(1000):
        a = rng.normal(size=4) * widths * rng.uniform(0.001, 2.5)
        pairing = overlap(a, widths)
        square = float(a @ tensor @ a)
        violation = max(violation, 2 * (1 - pairing) - square)
        reversal = max(reversal, abs(pairing - overlap(-a, widths)))
        change = rng.normal(size=(4, 4)) + 3 * np.eye(4)
        if abs(np.linalg.det(change)) >= 0.05:
            inverse = np.linalg.inv(change)
            moved = change @ a
            check = float(moved @ (inverse.T @ tensor @ inverse) @ moved)
            covariance = max(covariance, abs(check - square) / max(1, abs(square)))
            transformed += 1
    a = np.array([0.17, 0.04, 0.03, 0.08])
    scaling = abs(overlap(a, widths / 7) - overlap(7 * a, widths))
    assert abs(norm - 1) < 1e-12 and abs(gradient - (math.pi / width) ** 2) < 1e-11
    assert max(differences) < 1e-12 and covariance < 1e-9
    assert max(violation, reversal, scaling) < 1e-10
    assert overlap(np.array([widths[0], 0, 0, 0]), widths) == 0
    return dict(quadrature_order=160, overlap_comparisons=121, displacements=1000,
                coordinate_changes=transformed, maximum_excess=violation,
                maximum_quadrature_error=max(differences), normalization_error=abs(norm - 1),
                gradient_error=abs(gradient - (math.pi / width) ** 2),
                maximum_relative_covariance_error=covariance, reversal_error=reversal,
                dilation_error=scaling, example_exact_minimum=min(widths),
                example_guaranteed_bound=math.sqrt(2) * min(widths) / math.pi)


def modal():
    rng = np.random.default_rng(SEED)
    chain = uniform = euclidean = action_scaling = 0.0
    for _ in range(10000):
        n = int(rng.integers(2, 35))
        omega = np.exp(rng.normal(0, 1.7, n))
        p = rng.dirichlet(np.ones(n))
        directions = rng.normal(size=(n, 3))
        directions /= np.linalg.norm(directions, axis=1)[:, None]
        k = directions * (omega * rng.uniform(0, 1, n))[:, None]
        q = float(rng.integers(1, 7))
        energy = q * (p @ omega)
        cap = energy * (1 + rng.uniform(0, 3))
        scale = 10 ** rng.uniform(-6, 1)
        dx, dt = rng.normal(size=3) * scale, rng.normal() * scale
        theta = k @ dx - omega * dt
        unit = np.exp(1j * theta)
        amp = p @ unit
        gap = 1 - abs(amp)
        phase = p @ np.abs(theta)
        radius = np.linalg.norm(dx)
        step = radius + abs(dt)
        chain = max(chain, gap - abs(1 - amp), abs(1 - amp) - phase, phase - energy / q * step)
        uniform = max(uniform, gap / cap - step, gap * q / energy - step)
        euclidean = max(euclidean, gap / (math.sqrt(2) * cap) - math.hypot(radius, dt))
        rescaled = 0.25 * q * p
        action_scaling = max(action_scaling, abs((rescaled @ unit) / sum(rescaled) - amp))
    w = 1.7
    t = math.pi / (2 * w)
    time_zero = abs((np.exp(-1j * w * t) + np.exp(-3j * w * t)) / 2)
    k = 2.3
    space_zero = abs(math.cos(k * math.pi / (2 * k)))
    assert max(chain, uniform, euclidean) < 1e-10
    assert max(time_zero, space_zero, action_scaling) < 1e-12
    return dict(mode_families=10000, maximum_chain_excess=chain, maximum_step_excess=uniform,
                maximum_euclidean_excess=euclidean, two_mode_temporal_zero_residual=time_zero,
                two_mode_spatial_zero_residual=space_zero, canonical_rescaling_error=action_scaling)


def calibration():
    source = (HERE.parents[1] / "Patterns/Finite/Historical.lean").read_text(encoding="utf-8")

    def numbers(name):
        match = re.search(rf"^def {name} : List ℚ := \[([^\]]+)\]", source, re.M)
        return [Fraction(s.strip()) for s in match[1].split(",")]

    x, y = numbers("oilX"), numbers("oilY")
    slopes = numbers("sodiumSlopes")
    assert len(x) == len(y) == 58 and len(slopes) == 9
    xbar, ybar = sum(x[:57]) / 57, sum(y[:57]) / 57
    slope = sum((u - xbar) * (v - ybar) for u, v in zip(x[:57], y[:57])) / sum(
        (u - xbar) ** 2 for u in x[:57])
    intercept = ybar - slope * xbar
    delta = float(intercept * 1824 / 1825) ** 1.5 / 100
    training = delta * 4.128 / (6 * math.pi)
    published = 4.774 * 4.128 / (6 * math.pi)
    holdout = float(intercept + slope * x[57] - y[57])
    lithium = (4.141 + 4.134) / 2
    assert 1.045878715 < training < 1.045878725 and 1.0454925 < published < 1.0454935
    assert abs(holdout - 0.00188518) < 5e-9 and abs(float(sum(slopes) / 9) - 4.1311111) < 5e-8
    hbar = 6.62607015e-34 / (2 * math.pi)
    c = 299792458
    return dict(training_drops=57, reserved_drop=58, sodium_slopes=9,
                mean_sodium_slope_in_1e_minus15_V_s=float(sum(slopes) / 9),
                reported_sodium_slope_in_same_units=4.128, training_delta_in_1e_minus10_statC=delta,
                training_sQ_in_1e_minus27_erg_s=training, published_sQ_in_same_units=published,
                drop58_prediction_minus_reading=holdout, reserved_lithium_mean=lithium,
                lithium_minus_sodium_percent=100 * (lithium / 4.128 - 1),
                SI_hbar_J_s=hbar, SI_hbar_c_J_m=hbar * c, SI_hbar_c_over_sqrt2_J_m=hbar * c / math.sqrt(2))


def units_and_trips():
    scales = [Fraction(1, 3), Fraction(1), Fraction(5, 2), Fraction(11)]
    checks = 0
    for s in scales:
        for c in scales:
            for ell in scales:
                tau, energy = ell / c, s * c / ell
                for factor in scales:
                    assert energy * tau == s and ell / tau == c
                    assert (factor * ell) / factor == ell
                    assert c * (factor * tau) / factor == ell
                    assert factor * s * c / (factor * energy) == ell
                    assert (energy / factor) * (factor * tau) == s
                    assert (factor * ell) / (factor * tau) == c
                    checks += 1
    n = np.arange(256)
    integral = abs(np.exp(2j * math.pi * n).mean() - 1)
    quarter = abs(np.exp(2j * math.pi * n / 4).mean())
    assert max(integral, quarter) < 1e-12
    return dict(rational_anchor_and_partner_cases=checks, trips=256,
                one_turn_average_error=integral, quarter_turn_average_norm=quarter)


if __name__ == "__main__":
    results = dict(unit="MIN-1", seed=SEED, geometric=geometric(), published=modal(),
                   millikan=calibration(), units_and_trips=units_and_trips(), status="PASS")
    (HERE / "numeric.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("PASS: 10,000 modal families, 1,000 geometric displacements, 121 overlaps, "
          "the Millikan inverses, 256 exact scale cases and two trip sums.")
