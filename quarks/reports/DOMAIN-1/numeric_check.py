"""Recompute the DOMAIN-1 examples. Run with python -I -B numeric_check.py."""

import cmath
import itertools
import json
import math
from fractions import Fraction as F


def integral(x):
    return x.denominator == 1


def check_repeats():
    counts = (8, 9, 64, 65)
    means = []
    for n in counts:
        forward = F(sum((-1) ** i for i in range(n)), n)
        backward = F(sum(F(-1) ** (-i) for i in range(n)), n)
        assert forward == backward == F(n % 2, n)
        assert sum(1 for _ in range(n)) == n
        means.append(str(forward))
    return {"trip_counts": counts, "negative_return_means_both_directions": means,
            "unit_return_mean": 1}


def check_flavour():
    time_only = 0
    reverse = 0
    steps = tuple(F(i, 4) for i in range(5))
    for shares in itertools.product(steps, repeat=3):
        time = integral(sum(n * j for n, j in enumerate(shares, start=1)))
        modes = all(integral(j) for j in shares)
        time_only += time and not modes
        reverse += modes and not time
    assert time_only > 0 and reverse == 0
    for k in range(17):
        q = F(3*k, 4)
        first, second = 2*q/3, q/3
        assert first + 2*second == k
        assert (integral(first) and integral(second)) == (k % 4 == 0)
        assert (integral(first) and integral(2*second)) == (k % 2 == 0)
    common_q = F(1)
    time_at_common_q = 2*common_q/3 + 2*(common_q/3)
    assert integral(common_q) and not integral(time_at_common_q)
    return {"s_F": 1, "mode_indices": [1, 2, 3], "actions_per_index": list(map(str, steps)),
            "cases": len(steps)**3, "time_only": time_only, "modal_only": reverse,
            "up_steps_checked": [0, 16], "first_positive_Q_F": "3/4",
            "orbit_actions": ["1/2", "1/4"], "clock_repeat_contributions": ["1/2", "1/2"],
            "common_phase_only_example": {"Q_F": str(common_q), "time_reading": str(time_at_common_q)}}


def check_wave_energy():
    # QS-05, dμ=dξ/L. In these model units ω₁=1 and the first up step has A₁=1, A₂=1/2.
    modes = [(1, 1.0, 0.2), (2, 0.5, -0.7)]
    times = (-0.4, 0.0, 1.1)
    lengths = (32, 128, 512)
    modal = sum((n*a)**2 / 2 for n, a, _ in modes)
    assert modal == 1
    errors = []
    for cells in lengths:
        worst = 0
        for t in times:
            density = []
            for i in range(cells):
                x = (i + 0.5)*math.pi / cells
                # The squared √2 profile normalization cancels the factor 1/2 in energy.
                velocity = sum(-n*a*math.sin(n*t+d)*math.sin(n*x) for n, a, d in modes)
                slope = sum(n*a*math.cos(n*t+d)*math.cos(n*x) for n, a, d in modes)
                density.append(velocity**2 + slope**2)
            worst = max(worst, abs(math.fsum(density)/cells - modal))
        errors.append(worst)
    assert max(errors) <= 1e-12
    return {"method": "midpoint quadrature of the squared velocity and slope; modal energy by sum",
            "model_units": {"I": 1, "v": 1, "L": "pi", "omega_1": 1, "s_F": 1},
            "modes_index_amplitude_phase_radians": modes, "clock_readings": times,
            "cells": lengths, "modal_energy": modal, "max_abs_error_by_resolution": errors,
            "absolute_tolerance": 1e-12}


def check_wave_energy_general():
    # Integration round (review R15b): QS-05's waveEnergy at non-unit constants, by composite
    # Simpson quadrature, compared with the modal sum and with E_F/omega_1 = 4 Q_F / 3 = s_F at
    # the first up step Q_F = 3 s_F / 4. Amplitudes are QS-05's exampleAmp, A_n = sqrt(2 c_n/(I w_n)).
    I, v, L, s = 1.7, 2.3, 1.9, 1.3
    q = 3 * s / 4
    shares = {1: 2 * q / 3, 2: q / 3}
    phases = {1: 0.37, 2: -1.21}
    w = {n: n * math.pi * v / L for n in shares}
    amp = {n: math.sqrt(2 * shares[n] / (I * w[n])) for n in shares}
    modal = sum(I * w[n] ** 2 * amp[n] ** 2 / 2 for n in shares)
    target = 4 * w[1] * q / 3
    assert abs(modal - target) <= 1e-12 * target
    assert abs(target / w[1] - s) <= 1e-12

    def density(t, x, slope_weight):
        vel = sum(-amp[n] * w[n] * math.sin(w[n] * t + phases[n])
                  * math.sqrt(2) * math.sin(n * math.pi * x / L) for n in shares)
        slope = sum(amp[n] * math.cos(w[n] * t + phases[n])
                    * math.sqrt(2) * (n * math.pi / L) * math.cos(n * math.pi * x / L)
                    for n in shares)
        return vel ** 2 + slope_weight * slope ** 2

    def energy(t, cells, slope_weight=v ** 2):
        h = L / cells
        total = density(t, 0.0, slope_weight) + density(t, L, slope_weight)
        total += 4 * math.fsum(density(t, (2 * i + 1) * h, slope_weight)
                               for i in range(cells // 2))
        total += 2 * math.fsum(density(t, 2 * i * h, slope_weight)
                               for i in range(1, cells // 2))
        return I / 2 * (total * h / 3) / L

    times = (-0.83, 0.0, 0.29, 2.6)
    resolutions = (8, 32, 128, 512)
    errors = []
    for cells in resolutions:
        errors.append(max(abs(energy(t, cells) - modal) / modal for t in times))
    assert errors[-1] <= 1e-10
    # Negative control: the slope weighted by v instead of v^2 must fail at these constants.
    control = max(abs(energy(t, 512, slope_weight=v) - modal) / modal for t in times)
    assert control > 1e-2
    return {"method": "composite Simpson quadrature of QS-05's waveEnergy integrand; the rule is "
                      "exact to rounding for this trigonometric integrand at every resolution",
            "constants": {"I": I, "v": v, "L": L, "s_F": s, "Q_F": q, "phases": phases},
            "clock_readings": times, "cells": resolutions,
            "modal_energy": modal, "E_F_over_omega_1": target / w[1],
            "max_rel_error_by_resolution": errors, "relative_tolerance_finest": 1e-10,
            "negative_control_slope_weight_v_rel_error": control}


def check_electric():
    circles = (F(2, 3), F(2, 3), F(-1, 3))
    assert sum(circles) == 1 and not any(map(integral, circles))
    # Integration round (review R15c): J from QS-03's circles, J = eps(circX, circV) with mu = 1,
    # circX n J phi t = (r cos(n t + phi), sense(J) r sin(n t + phi)), r = sqrt(|J| / n).
    def sense(j):
        return 1.0 if j >= 0 else -1.0

    def circ_j(n, j, phi, t):
        r = math.sqrt(abs(j) / n)
        x = (r * math.cos(n * t + phi), sense(j) * r * math.sin(n * t + phi))
        vel = (-(r * n * math.sin(n * t + phi)), sense(j) * r * n * math.cos(n * t + phi))
        return x[0] * vel[1] - x[1] * vel[0]

    proton = ((1, 2 / 3, 0.0), (2, 2 / 3, math.pi / 2), (3, -1 / 3, math.pi))
    worst = 0.0
    for t in (-1.7, 0.0, 0.4, 3.1, 11.0):
        values = [circ_j(n, j, phi, t) for n, j, phi in proton]
        worst = max(worst, max(abs(a - j) for a, (_, j, _) in zip(values, proton)),
                    abs(sum(values) - 1))
    assert worst <= 1e-12
    return {"s_Q": 1, "signed_actions": list(map(str, circles)), "total": "1",
            "whole_passes": True, "individual_passes": 0,
            "from_circles_max_abs_error": worst}


def check_seven_returns():
    # A phase is represented by its numerator in Z/4; multiplying returns adds residues.
    joint_only = 0
    space_only = 0
    for residues in itertools.product(range(4), repeat=7):
        joint = sum(residues) % 4 == 0
        space = all(x == 0 for x in residues)
        joint_only += joint and not space
        space_only += space and not joint
    assert joint_only == 4**6 - 1 and space_only == 0
    # Integration round (review R15a): the colour sign by the complex exponential. On the grid of
    # eighths, e^{2 pi i m} = -1 exactly at m in Z + 1/2, and with the electric half turn e^{pi i}
    # and five unit returns the product is +1 exactly there.
    for eighths in range(-24, 25):
        m = F(eighths, 8)
        colour = cmath.exp(2j * math.pi * float(m))
        half_integer = integral(m - F(1, 2))
        assert (abs(colour + 1) <= 1e-12) == half_integer
        product = cmath.exp(1j * math.pi) * colour
        assert (abs(product - 1) <= 1e-12) == half_integer
    pair = [-1, -1, 1, 1, 1, 1, 1]
    assert math.prod(pair) == 1 and any(u != 1 for u in pair)
    return {"phase_residues": "quarter turns in each of seven spaces", "profiles": 4**7,
            "joint_only": joint_only, "space_only": space_only, "colour_eighths": [-24, 24],
            "electric_colour_example": pair, "product": math.prod(pair)}


def check_placements():
    counts = []
    for k in range(9):
        eligible = 0
        for locations in itertools.combinations_with_replacement(range(k), 4):
            terminal = tuple(F(locations.count(i), 4) for i in range(k))
            if all(map(integral, terminal)):
                assert terminal.count(1) == 1
                eligible += 1
        assert eligible == k
        counts.append(eligible)
    return {"s": 1, "test_grid": "all allocations of four quarters", "k": list(range(9)),
            "one_unit_placements": counts}


def check_detection():
    incoming = (F(3, 4), F(1, 4))
    assert integral(sum(incoming)) and not any(map(integral, incoming))
    def click(terminal):
        return [i for i, received in enumerate(terminal) if received == 1]

    outcomes = []
    for j, share in enumerate(incoming):
        assert share > 0
        terminal = tuple(int(i == j) for i in range(2))
        assert sum(terminal) == sum(incoming) and click(terminal) == [j]
        outcomes.append({"terminal": terminal, "clicks": click(terminal)})
    assert click(incoming) == []
    return {"incoming": list(map(str, incoming)), "unchanged_full_unit_bins": click(incoming),
            "supported_terminal_examples": outcomes}


if __name__ == "__main__":
    groups = {"repeats": check_repeats(), "flavour": check_flavour(),
              "flavour_quadrature": check_wave_energy(),
              "flavour_quadrature_general": check_wave_energy_general(),
              "electric": check_electric(),
              "seven_returns": check_seven_returns(), "placements": check_placements(),
              "observations": check_detection()}
    print(json.dumps({"unit": "DOMAIN-1", "passed": True, "groups": groups}, indent=2))
