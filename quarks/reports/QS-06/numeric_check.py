"""Reproduce the QS-06 spin checks with the Python standard library."""

import ast
import cmath
from fractions import Fraction as F
import json
import math
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROWS = HERE.parent / "observations.json"


def readings(b):
    """Action and three spin projections from four exact real quadratures."""
    x, y, u, v = map(F, b)
    upper, lower = x*x + y*y, u*u + v*v
    return upper + lower, x*u + y*v, x*v - y*u, (upper - lower) / 2


def fractions(values):
    return [str(value) for value in values]


def subdivisions():
    cases = []
    for b in [(1, 0, 0, 0), (1, 2, 3, -1)]:
        whole = readings(b)
        third = tuple(F(x, 3) for x in b)
        summed = tuple(3 * x for x in readings(third))
        cross = tuple(x - y for x, y in zip(whole, summed))
        assert tuple(3 * x for x in third) == b
        assert summed == tuple(x / 3 for x in whole)
        assert cross == tuple(2 * x / 3 for x in whole)
        assert sum(x*x for x in whole[1:]) == whole[0]**2 / 4
        cases.append(dict(quadratures=b, whole=fractions(whole),
                          summed=fractions(summed), cross=fractions(cross)))
    partitions = [(F(1, 3),)*3, (F(1, 2), F(1, 4), F(1, 4))]
    first_spins = []
    for parts in partitions:
        assert min(parts) > 0 and sum(parts) == 1
        assert readings((sum(parts), 0, 0, 0)) == (1, 0, 0, F(1, 2))
        first_spins.append(readings((parts[0], 0, 0, 0))[3])
    assert first_spins == [F(1, 18), F(1, 8)]
    return dict(units="spin action units for Q, Sx, Sy, Sz, in that order",
                coherent_thirds=cases, first_axial_readings=fractions(first_spins),
                first_reading_partitions=[fractions(p) for p in partitions])


def turns_and_return():
    tol = 2e-14
    turns = []
    b = (1 + 2j, 3 - 1j)
    for count, sign, expected_share in [(0, 1, 1), (1, -1, 0), (2, 1, 1)]:
        theta = math.tau * count
        upper, lower = cmath.exp(-0.5j * theta), cmath.exp(0.5j * theta)
        residual = max(abs((u - sign) * v) for u, v in zip((upper, lower), b))
        arm = abs((1 + upper) / 2)**2
        formula = math.cos(theta / 4)**2
        assert max(residual, abs(arm - expected_share), abs(formula - arm)) < tol
        turns.append(dict(full_turns=count, sign=sign, amplitude_error=residual,
                          equal_arm_share=arm, cosine_share=formula))
    phases = [k * math.tau / 3 for k in range(3)]
    direct = sum(cmath.exp(1j * phi) for phi in phases)
    # In the exact basis 1, i sqrt(3), the cube roots have rational coefficients.
    roots = [(F(1), F(0)), (F(-1, 2), F(1, 2)), (F(-1, 2), F(-1, 2))]
    assert all(x*x + 3*y*y == 1 for x, y in roots)
    assert tuple(map(sum, zip(*roots))) == (0, 0)
    assert abs(direct) < tol
    returns = []
    for q in [F(0), F(-1), F(1, 3), F(1, 2), F(1), F(2)]:
        distance = abs(cmath.exp(1j * math.tau * float(q)) - 1)
        integer = q.denominator == 1
        assert (distance < tol) == integer
        returns.append(dict(action_over_unit=str(q), distance_from_one=distance,
                            phase_returns=integer, positive_packet_test=integer and q > 0))
    return dict(angular_units="radians", tolerance=tol, turns=turns, unit_phase_sum_abs=abs(direct),
                cancelled_action_exact=0, complete_packet_tests=returns)


def integrate_profile(n, b, omega, storage):
    """Midpoint integration in η and a periodic eight-by-eight grid in α and β."""
    phases = [cmath.exp(-1j * math.tau * k / 8) for k in range(8)]
    deta = math.pi / (2*n)
    integrals = [[], [], [], [], [], [], []]
    amplitude = math.sqrt(2 / (storage * omega))
    for i in range(n):
        eta = (i + 0.5) * deta
        c, s = math.cos(eta), math.sin(eta)
        weight = 2*c*s*deta / len(phases)**2
        for ea in phases:
            for eb in phases:
                a, d = amplitude * ea * b[0], amplitude * eb * b[1]
                phi = c*a + s*d
                velocity = -1j * omega * phi
                # The inverse round metric weights the α and β derivatives by sec²η and csc²η.
                grad_sq = abs(-s*a + c*d)**2 + abs(-1j*c*a)**2/c**2 + abs(-1j*s*d)**2/s**2
                integrals[0].append(weight)
                integrals[1].append(-storage * (phi.conjugate() * velocity).imag * weight)
                integrals[2].append(storage/2 * (abs(velocity)**2 + omega**2/3 * grad_sq) * weight)
                # Project the displacement back onto both normalized modes at τ=0.
                for j, position in enumerate((c*ea.conjugate(), s*eb.conjugate())):
                    projection = math.sqrt(2*storage*omega) * position * phi * weight
                    integrals[3 + 2*j].append(projection.real)
                    integrals[4 + 2*j].append(projection.imag)
    return tuple(map(math.fsum, integrals))


def wave_checks():
    # Positive-frequency mode. Take s_S = 4, Ω_S = 2 and I = 3 in the chosen units.
    scale, storage, s_unit = 2.0, 3.0, 4
    omega = math.sqrt(3) * scale
    assert readings((2, 0, 0, 0)) == (s_unit, 0, 0, F(s_unit, 2))
    results = []
    for b in [(2 + 0j, 0j), (1 + 2j, 3 - 1j)]:
        q = float(readings((b[0].real, b[0].imag, b[1].real, b[1].imag))[0])
        expected = (1, q, omega*q)
        levels = []
        errors = []
        for n in (32, 64, 128, 256):
            values = integrate_profile(n, b, omega, storage)
            recovered = [complex(*values[3:5]), complex(*values[5:7])]
            scale_b = max(map(abs, b))
            worst = max([abs(got / want - 1) for got, want in zip(values[:3], expected)] +
                        [abs(got-want)/scale_b for got, want in zip(recovered, b)])
            levels.append(dict(eta_cells=n, measure=values[0], action=values[1],
                               energy=values[2], recovered_pair=[(z.real, z.imag) for z in recovered],
                               max_relative_error=worst))
            errors.append(worst)
        ratios = [old / new for old, new in zip(errors, errors[1:])]
        assert all(3.95 < ratio < 4.05 for ratio in ratios) and errors[-1] < 1e-5
        results.append(dict(quadratures=[(z.real, z.imag) for z in b], modal_action=q,
                            modal_energy=expected[2], quadrature=levels, error_ratios=ratios))
    w3 = math.sqrt(15) * scale
    beat = (w3 - omega) / scale
    assert abs(beat - 2.140932) < 1e-6
    assert abs(w3 / omega - math.sqrt(5)) < 2e-14
    # I-sp S265: the unnormalized witness has beta norm 1/2 and gradient 3/2.
    # The substitution u = sin²η in the derivative integral gives ∫₀¹(u+1)du.
    raw_gradient = F(1, 2) + 1
    assert raw_gradient / F(1, 2) == 3
    # The scalar branch is checked in scalar_against_control(), through the same finite-difference
    # code path as two nonzero k = 1 controls (review finding R9).
    rejected_slopes = []
    for slope in (F(-2, 3), F(5, 7)):
        a0, bound = F(7, 3), F(100)
        t = (bound + abs(a0) + 1) / abs(slope)
        value = a0 + t*slope
        assert abs(value) > bound
        rejected_slopes.append(dict(slope=str(slope), trial_bound=str(bound),
                                    time=str(t), displacement=str(value)))
    return dict(units="Q and spin in spin action units, ω per spin-clock time, energy in action/time",
                inputs=dict(Omega_S=scale, s_S=s_unit, storage=storage), profiles=results,
                method="Endpoint-free midpoint Haar quadrature. Eight angles on each phase circle integrate the degree-one cross harmonics exactly. Halving the radial step gives second-order convergence.",
                error_measure="Relative errors for measure, action and energy. Each complex coefficient error is divided by the largest magnitude in the input pair, including at an unoccupied coefficient.",
                relative_tolerance=1e-5, omega_1=omega, omega_3=w3, ratio=w3/omega,
                beat_over_Omega=beat, deviation_from_frozen_decimal=abs(beat-2.140932),
                normalized_gradient_exact=3, affine_bound_witnesses=rejected_slopes)


def hopf_point(eta, alpha, beta):
    """The Hopf chart of the unit three-sphere: z1 = cos(eta) e^{i alpha}, z2 = sin(eta) e^{i beta}."""
    return (math.cos(eta) * cmath.exp(1j * alpha), math.sin(eta) * cmath.exp(1j * beta))


def left_turned(axis, t, z1, z2):
    """First column of g(t)^-1 U for g(t) = exp(-i t sigma_axis / 2) and U with first column (z1, z2)."""
    c, s = math.cos(t / 2), math.sin(t / 2)
    if axis == 0:
        return c*z1 + 1j*s*z2, 1j*s*z1 + c*z2
    if axis == 1:
        return c*z1 + s*z2, -s*z1 + c*z2
    return cmath.exp(0.5j * t) * z1, cmath.exp(-0.5j * t) * z2


def wave_readings(wave, storage, scale, n=256, h=1e-5):
    """Action, spin-store energy and the three axis readings of a wave Phi(tau, z1, z2), all
    from finite differences of the wave itself on the Hopf-chart midpoint quadrature (eta cells n,
    8 x 8 periodic phases). Q = -I Im<Phi, Phi_tau>, E = (I/2)(|Phi_tau|^2 + Omega^2 |grad Phi|^2),
    S_axis = I Re<Phi_tau, G_axis Phi> with G_axis Phi = d/dt Phi(g(t)^-1 U) at t = 0."""
    deta = math.pi / (2*n)
    grid = [math.tau * k / 8 for k in range(8)]
    sums = [[], [], [], [], []]
    for i in range(n):
        eta = (i + 0.5) * deta
        ce, se = math.cos(eta), math.sin(eta)
        weight = 2*ce*se*deta / 64
        for alpha in grid:
            for beta in grid:
                def at(tau, e=eta, a=alpha, b=beta):
                    return wave(tau, *hopf_point(e, a, b))
                phi = at(0.0)
                dtau = (at(h) - at(-h)) / (2*h)
                d_eta = (at(0.0, e=eta + h) - at(0.0, e=eta - h)) / (2*h)
                d_alpha = (at(0.0, a=alpha + h) - at(0.0, a=alpha - h)) / (2*h)
                d_beta = (at(0.0, b=beta + h) - at(0.0, b=beta - h)) / (2*h)
                grad_sq = abs(d_eta)**2 + abs(d_alpha)**2 / ce**2 + abs(d_beta)**2 / se**2
                z1, z2 = hopf_point(eta, alpha, beta)
                gens = [(wave(0.0, *left_turned(ax, h, z1, z2)) - wave(0.0, *left_turned(ax, -h, z1, z2)))
                        / (2*h) for ax in range(3)]
                sums[0].append(-storage * (phi.conjugate() * dtau).imag * weight)
                sums[1].append(storage / 2 * (abs(dtau)**2 + scale**2 * grad_sq) * weight)
                for ax in range(3):
                    sums[2 + ax].append(storage * (dtau.conjugate() * gens[ax]).real * weight)
    return tuple(map(math.fsum, sums))


def laplace_and_wave_equation(wave, scale, probes, h=1e-3):
    """At chart probes: the Laplace-Beltrami operator of ds^2 = deta^2 + cos^2 eta dalpha^2 + sin^2 eta dbeta^2
    by nested central differences (the formula of Pilot.R.SS.lapHopf), the ratio Delta Phi / Phi, and the
    residual Phi_tautau - Omega^2 Delta Phi of the wave equation."""
    out = []
    for eta, alpha, beta in probes:
        def f(e, a, b, tau=0.0):
            return wave(tau, *hopf_point(e, a, b))

        def weighted_eta_slope(e):
            return math.sin(e) * math.cos(e) * (f(e + h, alpha, beta) - f(e - h, alpha, beta)) / (2*h)
        radial = (weighted_eta_slope(eta + h) - weighted_eta_slope(eta - h)) / (2*h) / (math.sin(eta)*math.cos(eta))
        d2_alpha = (f(eta, alpha + h, beta) - 2*f(eta, alpha, beta) + f(eta, alpha - h, beta)) / h**2
        d2_beta = (f(eta, alpha, beta + h) - 2*f(eta, alpha, beta) + f(eta, alpha, beta - h)) / h**2
        lap = radial + d2_alpha / math.cos(eta)**2 + d2_beta / math.sin(eta)**2
        accel = (f(eta, alpha, beta, h) - 2*f(eta, alpha, beta) + f(eta, alpha, beta, -h)) / h**2
        value = f(eta, alpha, beta)
        out.append(dict(probe=[eta, alpha, beta], laplacian=[lap.real, lap.imag],
                        ratio=None if abs(value) == 0 else [(lap/value).real, (lap/value).imag],
                        wave_equation_residual=abs(accel - scale**2 * lap)))
    return out


def scalar_against_control():
    """The bounded rotation-invariant k = l = 0 scalar against two k = 1 positive-frequency controls, through the
    same code path. The controls must give Q = |b|^2, S = b^dagger sigma b / 2, E = sqrt3 Omega Q, Delta = -3 and a zero
    wave-equation residual; the constant must give zero for all of them and be invariant under left turns, which
    the controls are not. Any error in the generators, the gradient, the measure or the time derivative fails
    the controls."""
    scale, storage = 2.0, 3.0
    omega = math.sqrt(3) * scale
    tol = 1e-5

    def control(b):
        amp = math.sqrt(2 / (storage * omega))
        return lambda tau, z1, z2: amp * cmath.exp(-1j * omega * tau) * (z1.conjugate()*b[0] + z2.conjugate()*b[1])

    constant_value = complex(7/3, -2/5)
    cases = [("control_axial", control((2 + 0j, 0j)), (2 + 0j, 0j)),
             ("control_generic", control((1 + 2j, 3 - 1j)), (1 + 2j, 3 - 1j)),
             ("scalar_constant", lambda tau, z1, z2: constant_value, None)]
    probes = [(0.4, 0.3, 1.1), (1.0, 2.2, -0.7), (0.9, -1.4, 0.2)]
    results = []
    for name, wave, b in cases:
        q, e, sx, sy, sz = wave_readings(wave, storage, scale)
        lap = laplace_and_wave_equation(wave, scale, probes)
        z = hopf_point(0.7, 0.5, -0.9)
        turned = [wave(0.0, *left_turned(ax, 0.83, *z)) for ax in range(3)]
        invariance = max(abs(t - wave(0.0, *z)) for t in turned)
        if b is None:
            assert max(abs(q), abs(e), abs(sx), abs(sy), abs(sz)) < 1e-12
            assert all(max(map(abs, p["laplacian"])) < 1e-6 and p["wave_equation_residual"] < 1e-6 for p in lap)
            assert invariance < 1e-15
            target = dict(Q=0, E=0, S=[0, 0, 0], laplacian=0, invariant=True)
        else:
            b0, b1 = b
            want_q = abs(b0)**2 + abs(b1)**2
            want_s = [(b0.conjugate()*b1).real, (b0.conjugate()*b1).imag, (abs(b0)**2 - abs(b1)**2) / 2]
            want_e = omega * want_q
            errors = [abs(q - want_q) / want_q, abs(e - want_e) / want_e] + \
                     [abs(got - want) / want_q for got, want in zip((sx, sy, sz), want_s)]
            assert max(errors) < tol, (name, errors)
            for p in lap:
                assert abs(p["ratio"][0] + 3) < 1e-4 and abs(p["ratio"][1]) < 1e-4, (name, p)
                assert p["wave_equation_residual"] < 1e-4 * abs(wave(0.0, *hopf_point(*p["probe"]))) * 3 * scale**2 + 1e-9
            assert invariance > 1e-3
            target = dict(Q=want_q, E=want_e, S=want_s, laplacian_ratio=-3, invariant=False)
        results.append(dict(wave=name, Q=q, E=e, S=[sx, sy, sz], laplace_probes=lap,
                            left_turn_change=invariance, target=target))
    return dict(units="Q and S in spin action units, E in action per spin-clock time; Omega_S = 2, I = 3",
                method="Finite differences of the wave itself (step 1e-5 for first derivatives, 1e-3 for the "
                       "Laplacian and the time acceleration), Hopf-chart midpoint quadrature with 256 eta cells "
                       "and 8 x 8 phases; the left-turn generators act on (z1, z2) by exp(i t sigma/2).",
                relative_tolerance=tol, cases=results)


def whole_rows():
    rows = json.loads(ROWS.read_text(encoding="utf-8"))["rows"]
    classified = {row["id"]: row for row in rows if row["id"].endswith("-CLS")}
    measured = {row["id"]: row for row in rows if row["id"].startswith("SPIN-H")}
    assert set(measured) == {"SPIN-H01a", "SPIN-H01b", "SPIN-H15a", "SPIN-H15b", "SPIN-H15c"}
    tests = []
    for key, row in measured.items():
        whole = key.removeprefix("SPIN-")
        cls = classified[f"ROSTER-{whole}-CLS"]
        assert row["label"] == "OBSERVED" and cls["label"] == "IMPORT"
        twice_j = int(row["value"].removeprefix("2j = "))
        b = ast.literal_eval(cls["value"])[1]
        winding = 1 if whole in {"H01a", "H01b"} else 0
        assert twice_j == abs(winding) and (-1)**twice_j == (-1)**b
        tests.append(dict(row=key, classification=cls["id"], B=b, twice_j=twice_j,
                          k=winding, h=0, turn_sign=(-1)**twice_j))
    delta = ast.literal_eval(classified["ROSTER-H06a-CLS"]["value"])[1]
    assert (-1)**3 == (-1)**delta and "SPIN-H06a" not in measured
    return dict(edition=1, observed_as_reported=tests,
                degree_three_capacity=dict(whole="H06a", B=delta, proposed_degree=3,
                                           sign=-1, measured_twice_j=None))


def main():
    report = dict(unit="QS-06", status="PASS", exact_subdivisions=subdivisions(),
                  phase_checks=turns_and_return(), wave_checks=wave_checks(),
                  scalar_branch_against_controls=scalar_against_control(), measured=whole_rows())
    (HERE / "numeric.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n",
                                       encoding="utf-8")
    print("PASS: coherent subdivisions, turns, phase return, two Haar integrals at four resolutions, "
          "degree-three spectrum, scalar branch against two k = 1 controls on one code path, "
          "and five measured whole rows.")


if __name__ == "__main__":
    main()
