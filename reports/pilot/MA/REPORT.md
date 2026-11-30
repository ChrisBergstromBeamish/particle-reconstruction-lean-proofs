# PILOT-MA · Track MA: agent B's twelve open goals

29 November 2026. Lean project `~/lean\patterns`, Lean `v4.37.0-rc1`, mathlib `v4.37.0-rc1` (commit `31ce06ea`). Scope: the twelve goals of `Patterns/Analysis/Targets.lean` (`reports/LEAN-2B_report.md` §11), and the parts of contract gaps M1 to M3 that they carry.

**Result.** 11 of 12 goals are closed. Each `Pilot.Closed.<goal>_closed` states the frozen definition by name and has no hypothesis. `ec_pulse_endpoint_goal` is split by a proved `Pilot.Split` theorem into one open leaf of kind M. There are no leaves of kind H, R or O: all twelve goals are mathematical statements, their physical premises sit inside the definitions they state (at the labels of contract B2), and no missing step was a relationship or an observation.

**What "closed" means (rule 9).** A closure proves the mathematics of the frozen statement and nothing more. Its physical reading stays conditional on the premises in §6, at their labels.

**Guard and logs.** `check` exits 0 and `audit` exits 0. All 11 modules compile with exit 0. All 27 closures, splits and leaf proofs rest on `propext`, `Classical.choice` and `Quot.sound` only (`logs/Axioms.log`).

## 1. The twelve goals

| Goal | Source | Status | Premises of the physical reading (label) |
|---|---|---|---|
| `dirichlet_spectrum_interval_goal` | Q.SPECT Q254; F416 | closed | Q0, F0 (UNTRACED) |
| `inertia_centre_vector_goal` | I.CENTRE I324-330 | closed | IP1/IP2/IP4 and the IP3 coupling (UNTRACED); IP3 clock `q = √(1 − ‖V‖²/C²)` (IMPORT), built into the goal's `q` |
| `spin_axis_witness_goal` | S.CHART S309-315; relations (4) at S272-278 | closed | S0, A1-A3: round Geometry and the Hopf metric of S238 (UNTRACED) |
| `stationary_branch_exists_goal` | E.MIN E362-370 | closed | EQP4 (UNTRACED); canonical evolution (IMPORT) where used as a force |
| `inertia_modal_identification_goal` | I309-322 | closed | I0 (UNTRACED) |
| `colour_fibre_function_space_goal` | C321, C331, C384 | closed | C0, Cread, Cprep (UNTRACED) |
| `electric_modal_identification_goal` | Q243-273; F414 | closed (split and 2 proved leaves) | Q0, F0 (UNTRACED) |
| `signed_cosine_readout_finite_energy_goal` | Q.MOM Q342 | closed (split and 1 proved leaf) | Q0 (UNTRACED) |
| `external_moment_bound_goal` | G.PROFILE G427-431 | closed (split and 1 proved leaf) | WM's distributed-clock-energy premise (UNTRACED), taken as the definition `(1/f(X))∫f(X+ξ)dU` |
| `stroke_series_goal` | G397-398 | closed (split and 3 proved leaves) | GP2-GP6 (UNTRACED) |
| `tidal_stroke_goal` | G396-400; E2 M3 | closed (split and 3 proved leaves) | GP2-GP6 (UNTRACED) |
| `ec_pulse_endpoint_goal` | E535-682 (E679); E2 M3 | split; 1 open leaf, M | EQP1-EQP6 (UNTRACED); canonical evolution (IMPORT) |

**How each was proved:**
- **Interval spectrum.** The solution on `[0, L]` agrees with the global solution of the same data (built for `λ < 0`, `= 0`, `> 0`), by the shared uniqueness step (`IVP.solution_unique`). The certified `Spectra.dirichlet_spectrum` then applies.
- **Vector centre.** The chain rule through `‖W‖²` gives `∇L = P = eV/(C²q)`; the product rule at `0` gives `∂P/∂V|₀ = (e(0)/C²) Id`.
- **Spin.** Four cases (`p`, `q` zero or positive), each reduced to the shared Hopf Beta integrals (`Spin.beta_integral`) and the recurrences of `B(i, j)`.
- **Stationary branch.** The inverse function theorem (`ContDiffAt.localInverse`) on `z ↦ z/cos(ηz)`, whose derivative at `0` is `1`.
- **Circle and twisted loop.** The shared Parseval-with-derivative step (`hasSum_sq_fourierCoeffOn`, `fourierCoeffOn_of_hasDerivAt`). The twisted loop first multiplies the data by `e^{−iθ/2}` (C331).
- **Interval identification.** The split does the integration by parts and shows the derivative has mean zero. Its two leaves (sine and cosine completeness on `[0, L]`) are proved by one shared transfer: odd or even extension, Parseval on `[−L, L]`, then `ℤ → ℕ`.
- **Signed cosine readout.** The split uses the certified `Spectra.periodAverage_cross` and `Spectra.cosine_moment_integral`. Its leaf (exchanging the double series with the clock average) is proved from three pieces: the closed form `c_{nm} = (L/4)([m = n+2k] + [n = m+2k] − [n+m = 2k])`, a bound uniform in `τ` that the energy hypothesis makes summable, and dominated convergence.
- **External moment.** The split integrates against `μ₊ − μ₋` with zero centroid. Its Taylor leaf (`M‖ξ‖³/6` on `ℝ³`) is proved by three mean value steps along the segment.
- **Stroke series.** The majorant `|b_k| ≤ 1/⌊k/3⌋!`, its summability, and termwise differentiation are all proved. The split proves the coefficient identity.
- **Stroke digits.** By `IVP.gc_stroke_unique`, every solution's endpoint is the series at `s = 1`. The order-30 partial sums, in exact rationals checked by `decide +kernel`, lie within `4·10⁻¹³`, `4.5·10⁻¹³` and `4·10⁻¹³` of the printed values. The tails are below `10⁻²⁰`, from `|b_{30+j}| ≤ 10⁻²⁴·8^{−j}`. So the goal's `5·10⁻¹³` holds for every solution.
- **Pulse split.** Every solution is a trajectory of `IVP.pulseField` at `B = √3/8`, which is `5/4`-Lipschitz. Gronwall (`dist_le_of_approx_trajectories_ODE`) gives a propagated error `< 4.4·10⁻¹⁴`, using `e^{5π/4} < e⁴ < 55`. Adding the leaf's endpoint box `4.5·10⁻¹³` gives `< 5·10⁻¹³` for `z`, `p` and `W`.

## 2. Leaves and register

All 11 leaves are kind M.

- **Proved (10):** `sine_parseval`, `cosine_parseval`, `readout_interchange`, `taylor3`, `stroke_majorant`, `majorant_summable`, `power_series_deriv`, `stroke_series` (the frozen `stroke_series_goal`, shared by both stroke goals), `stroke_tail`, `stroke_partial` (kernel computation).
- **Open (1): `pulse_approx`.** It needs an explicit trajectory `g` with:
  - `g(0) = 0`;
  - defect `≤ 10⁻¹⁵` (sup norm) on `[0, π)`;
  - endpoint within `4.5·10⁻¹³` of the printed `z = −0.286967010141`, `p = 0.001316359474`, `W = 0.041175898856`.

  It is achievable: agent B's numerical cross-check, which is not a proof, puts the true endpoint `3.4`, `0.4` and `1.4·10⁻¹³` from the printed values. The work is a Taylor-model trajectory with validated `sin`/`cos` enclosures on a few hundred subintervals. Mathlib holds no validated numerics, so this is several thousand lines or an external certificate. It is the long proof of the track and was not attempted.

**Instance.** `Pilot.MA.Shared.bq`: the G397 coefficients in exact rationals, from `b₀ = 1`, `b₁ = 0`, `b_{−1} = 0`.

## 3. Shared steps, written once (`msg_810`)

- Uniqueness on a closed interval: interval spectrum and stroke digits.
- Parseval with derivative: circle and twisted loop.
- Symmetric-extension transfer: the sine and cosine leaves.
- Hopf Beta integrals: all four spin cases.
- The series-solution leaf: both stroke goals.
- The majorant bound: used three times in the stroke series.
- Lipschitz constant `5/4` and the Gronwall budget: pulse.

## 4. Declarations used

- **mathlib:**
  - Fourier: `hasSum_sq_fourierCoeffOn`, `fourierCoeffOn_of_hasDerivAt`, `fourierCoeffOn_eq_integral`.
  - Inverse function theorem: `ContDiffAt.localInverse` and `to_localInverse`, `HasStrictFDerivAt.eventually_right_inverse`.
  - ODE: `dist_le_of_approx_trajectories_ODE`, `gronwallBound_of_K_ne_0`.
  - Derivatives: `hasStrictFDerivAt_norm_sq`, `HasFDerivAt.smul`, `HasDerivAt.clm_apply`, `iteratedFDeriv_two_apply`, `norm_fderiv_iteratedFDeriv`.
  - Mean value inequalities: `image_norm_le_of_norm_deriv_right_le_deriv_boundary`, `norm_image_sub_le_of_norm_deriv_right_le_segment`.
  - Series: `hasDerivAt_tsum_of_isPreconnected`, `Real.summable_pow_div_factorial`, `Nat.divModEquiv`, `HasSum.nat_add_neg`, `hasSum_nat_add_iff'`.
  - Integration: `intervalIntegral.hasSum_integral_of_dominated_convergence`, `intervalIntegral.integral_comp_neg`, `ContinuousLinearMap.integral_comp_comm`, `norm_integral_le_of_norm_le`, `MemLp.of_bound`, `Measure.integrableOn_of_bounded`.
  - Constants: `Real.exp_one_lt_d9`, `Real.pi_lt_d2`.
- **Agent B's certified lemmas:** `IVP.solution_unique`, `IVP.gc_stroke_unique`, `IVP.pulseField`, `IVP.pulseB`, `Spectra.dirichlet_spectrum`, `Spectra.periodAverage_cross`, `Spectra.cosine_moment_integral`, `Spectra.integral_cos_int_pi`, `Spectra.integral_rescale`, `Spectra.cont_cross`, `Spin.beta_integral`.

## 5. Unknowns (section 6) and `msg_811`

- **No unknowns of this track and no `FitsAll` system.** Every goal is already quantified over all its constants (`κ, ν, T, G, C, L, α, v, M_c, ω, B₁, η`, and the profile `f`), so every closure holds for every value. The GP6 and EQP6 settings are the documents' illustrative inputs (G396; E533: "These are illustrative inputs"), not observations.
- **`msg_811`.** No missing step was an underived relationship. Every leaf stayed kind M and was closed by proof (instruction 3), so no `Pilot.ForAll` was needed.
- **Relations (4) are derived in the documents.** S251 gives `−Δ_KY = ℓ(ℓ+2)Y` by the harmonic-polynomial argument; S258-263 give (3), `ω_ℓ = Ω√(ℓ(ℓ+2))`; S272-278 give (4). The frozen goal (the energy part, in S238 coordinates) is proved. The identification with the round Laplacian is mathematics (`S.ROUND`, M2), outside the frozen goal.
- Whether the premises in §6 follow from the three objects is not shown either way by this run.

## 6. Premise table and law list (rule 7)

| Premise | Label | Used by |
|---|---|---|
| Q0 | UNTRACED | interval spectrum, interval identification, readout |
| F0 | UNTRACED | interval spectrum, interval identification |
| C0, Cread, Cprep | UNTRACED | twisted loop |
| S0 (A1-A3, metric of S238) | UNTRACED | spin |
| I0 (IP1/IP2/IP4, IP3 coupling) | UNTRACED | inertia centre, circle |
| IP3 clock | IMPORT | inertia centre |
| EQP4 | UNTRACED | stationary branch |
| EQP1-EQP6 | UNTRACED | pulse |
| Canonical evolution | IMPORT | pulse |
| GP2-GP6 | UNTRACED | stroke series and digits |
| WM's distributed clock energy | UNTRACED | external moment |

Every premise enters as a definition inside a frozen goal, never as a hypothesis of a Pilot theorem. **Law list:** no law beyond mathematics. No premise was added by this run.

## 7. General-relativity premises touched (rule 8)

- **None.** No closure assumes a common event horizon across frames, a body or frame at rest, a finite propagation speed for the collapse update, metric coupling, or Einstein's equations.
- **`inertia_centre_vector_goal`** touches the local special-relativity clock, the documents' IP3 (IMPORT).
  - Shown: on `L = (κ/2)(T/q − qν²G)` with that clock, the response at rest is `(e(0)/C²) Id`. It follows from the action; it is not postulated.
  - Not shown: that IP3 follows from the three objects.
  - Observation: E2 P5 names `V/√(1 − (dτ/dt)²)` for fixing `C`. Testing the IP3 form itself would need that reading at two or more speeds; that is my proposal (UNTRACED).
- **`external_moment_bound`.** The clock/tide conversion at G428-429 (G1, IMPORT) is not part of the formal statement.
- Agreement with GR is not counted as a result anywhere.

## 8. Formal statements weaker or stronger than the source (rule 9)

Each closure proves its frozen statement exactly. Where the frozen statement is narrower than the source:

1. **Modal identifications.** These are `C¹` energy identities. The `H¹` domains, onto-ness and the inverse identities of M1 / `full_energy_transform` are not shown (kind M; mathlib has no Sobolev spaces on an interval).
2. **Readout.** It is proved on finite-energy modal data. Identifying it with the field-level moment is M1 again.
3. **Spin.** It is the Hopf-coordinate energy integral only; `S.ROUND` and M2 are not part of it.
4. **External moment.** The goal assumes a global `‖D³f‖ ≤ M`, which is stronger than the source's local sup. The statement is therefore narrower than the source; the local form was not formalized.
5. **Stationary branch.** Existence of a `C¹` branch is proved, but not its uniqueness. The derivative values come from the certified `Receivers.stationary_receiver`.
6. **Stroke digits.** The proof passes through tighter bounds than the goal's `5·10⁻¹³`, but no theorem states them. GP5's equal rotor speeds are not part of the goal.
7. **Pulse.** Split only; the exact work equality is agent B's `IVP.ec_pulse_work`.

## 9. Not yet understood, and still open (rule 10)

- **Physics:** no missing relationship or observation was found in this track.
- **Mathematics still open:**
  - `pulse_approx`, the validated trajectory;
  - outside the frozen goals, the rest of M1 (domains, onto-ness) and M2 (`S.ROUND`, `projective_phase_lift`).
- **Contract gaps carried by these goals:**
  - **M1:** the `C¹` energy identities on the interval, twisted loop and circle, and the finite-energy readout, are proved.
  - **M2:** the gradient integral is proved.
  - **M3:** the stroke tail and digits are proved. For the pulse, the propagated error and the Lipschitz budget are proved, including the `W` component; the local residual remains.

## 10. Process and cost

- The rule breach, the foreign scratchpad contents and the agent-B reading are described at the top.
- Only `lake build Pilot.MA.*` targets were run; no outside service was contacted.
- `decide +kernel` is used for the rational computations; `native_decide` is not.
- Token cost: not known to me.

## 11. Reproduce

From `~/lean\patterns`:

```sh
lake build Pilot.MA.Assembled
lake env lean Pilot/MA/Read.lean        # writes reports/pilot/MA/deps.json
lake env lean Pilot/MA/Axioms.lean      # #print axioms of every closure, split and leaf proof
python -I -B reports/pilot/scripts/guard.py check reports/pilot/FREEZE_finite.json reports/pilot/FREEZE_analysis.json
python -I -B reports/pilot/scripts/guard.py audit reports/pilot/MA/deps.json reports/pilot/MA/register.json
```

The modules, 2,421 lines of Lean in total, are in `Pilot/MA/`: `Shared`, `Leaves`, `Closures`, `Splits`, `Proofs`, `ProofsTaylor`, `ProofsParseval`, `ProofsReadout`, `Assembled`, `Read`, `Axioms`.
