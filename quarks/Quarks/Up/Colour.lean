import Mathlib
import Quarks.Core.Types
import Quarks.Core.Premises
import Quarks.Up.Targets.Colour
import Patterns.Analysis.Colour
import Patterns.Finite.Algebra
import Pilot.MA.Closures

set_option linter.style.longLine false

/-!
# Quarks.Up.Colour (QS-04): the colour step of the up construction

The colour wave of the prepared whole on the marked loop. The whole of `III-up.md` section III-09 (one tagged
proton at one place in a flat local laboratory) is prepared on the marked colour loop, the oriented circle
`K_C = ℝ/2πℤ` marked at zero, carrying a real wave that changes sign on one circuit. The step computes the three
directed lines of the prepared wave, their readings in the trial unit, the marked reflection and the occupied
directional zero, and tests their energies and signs in the declared colour units, against the frozen targets
`Quarks.Up.Targets.Colour`. Each closure `Closed.*` concludes its frozen target by name. No line carries a species
label in this step.

**The author's setup, as `III-up.md` records it ("The setup, in these words").** "The observer prepares or
identifies one whole hadron, for example a proton, at one place in `M^{3,1}`. The whole is what is observed. It has
one wave on each of the seven separate internal spaces ... Nothing is assumed about three smaller patterns inside
it. Only afterwards does the calculation take the Fourier transform, or its equivalent on each internal space, and
ask whether components that look like quarks appear there." The author's words (HINT, 16 November 2026, `msg_112`,
OPL-0108, also located at BN-E15; no ruling ID was supplied): "This is an important point... Only afterwards do we
look at it and ask whether it looks like three smaller patterns inside" and "I don't think it has the three
patterns, just what is observed. That said, you might see the patterns if you take the fourier transform (or the
equivalent for the internal space).  The stability comes from the small amount of admissable possibilities that are
passed from granularity to collapse." On the colour loop the equivalent of the transform is the expansion in the
half-integral harmonics `e^{imθ}`, `m ∈ ℤ + 1/2`, with the directed coefficients `a_m` (`I-col.md`, "The complete
free solution", (2)). The author's colour question (HINT, 16 November 2026, `msg_113`, OPL-0109; no ruling ID was
supplied): "There is a decent chance that it dissapears due to destructive interference. This is actually a pretty
good clue. If it looks like things cancel each other out, then I don't think they can have a mass equivalent. This
is from conservation mass energy laws. Can you answer this question? When separated, does a force arise from color
(the way it does from charge)?"

**What is proved here, and on what.** Every closure and lemma is mathematics on the colour Form of
`Quarks.Core.Types.Colour` (the band values `m = b + 1/2`, the line energy `E_m = M(νm)²|a_m|²`, the signed
reading `J_m = Mνm|m||a_m|²`, the trial unit `J_* = Mν/8`, the marked reflection `m ↦ −m`). The Form's physical
selections are **UNTRACED**: CC-P01 (OPL-0376, the marked loop with sign return, on whose half-integral bands every
result here lives), CC-P02 (OPL-0160, the uniform quadratic action with `M, ν > 0`, whose canonical energy and
current are `h` and `j`), CC-P03 (OPL-0161, the registered comparison and conjugate pairing), CC-P04 (OPL-0162, the
colour reading of a whole as the directional reading, with the marked reflection as candidate physical reversal)
and CC-P05 (OPL-0163-0164, the trial unit `J_* = Mν/8` and the trial count `J_C/J_*`); the reflection as the
physical reversal also rests on AS-P03-P09. A closure's physical reading is conditional on the UNTRACED selections
its source's end state names (per claim in `quarks/reports/QS-04/laws.json`); claims.json `h_heads` are the
hypothesis heads a closure may assume. The mathematics assumes none, which gives the strongest statement. Every
claim also inherits the document-level conditions of
claims.json (`conditions_all`: the cumulative Part II handover SW-II-H, U-II, not yet agreed; the author's held
premises OP-G1 to OP-G8) for its physical reading; the mathematics of no closure here uses a Part II result.
Every reading is in the declared colour units of `III-up.md` section III-18, block 7 (`M = 1`, `ν = 2`, normalized
measure `dθ/2π`) or in the explicit constants `M, ν`; no laboratory calibration enters, and no action unit of
another space is borrowed (`III-up.md` section III-14, "Transformation of the units").

**The second route: the readings by quadrature on the loop.** The modal formulas of the Form are identified with
the integrals that define the readings on the loop, `E_C = ∫ (M/2)(p² + ν²w_θ²) dμ`, `J_C = ∫ −M p w_θ dμ`,
`E_± = (M/4) ∫ (p ∓ νw_θ)² dμ` with `dμ = dθ/2π` (`I-col.md`, "The return, the action and the two currents"
and (3)), for the free wave `w = √2 Re Σ a_m e^{i(mθ − ω_mτ)}` of every finite set of lines at every clock
reading (`Lemma.loop_readings`), through the pilot's closure of the twisted Parseval identity (provisional, below).
The wave obeys the sign return and the free equation `p_τ = ν²w_θθ` (`Lemma.wave_twisted`, `Lemma.free_equation`),
and the marked reflection is the reflection of the loop about the mark, `w(τ, θ) ↦ w(τ, −θ)`, interchanging
`E₊` and `E₋` (`Lemma.wave_reflect`).

**Cancellation, the line count and the amplitude.** Complete cancellation of a wave leaves no energy, `E[u + (−u)]
= 0`, and the wave itself vanishes (`Lemma.complete_cancellation`): the author's first hint holds exactly for wave
cancellation. A cancelled signed reading is different: a line and its reflected line in any band give `J_C = 0`
with the energy of both lines in place (`Lemma.occupied_zero_band`; the frozen target is its band-`0` instance).
The number of lines is a preparation datum: `k` lines carry the three-line wave's whole reading for every `k ≥ 1`,
at trial count `1/k` per line (`Lemma.k_line_wave`), so the count `1/3` per line is read on CC-P05's unit from the
preparation, not selected by a colour equation. Scaling the amplitudes scales `E_C`, `J_C` and the positive action
by `λ²` and keeps the Form (`Lemma.amplitude_scaling`, `Lemma.no_least_action_lines`): the free loop has no least
positive action, which is why the closing below is missing. The directional bound also holds on the full
finite-energy domain of the certified coefficient carrier (`Lemma.directional_bound_fe`).

**The word "up".** "Up" names the label that the line assignment of section III-09 gives a colour line (UP-N1,
**UNTRACED**: electric mode `n` paired with colour band `m = n − 1/2`), with the BN-E15 dictionary (**IMPORT**,
comparison only). No statement of this step uses UP-N1 or BN-E15: every statement is about lines, energies,
signed readings and trial counts. The species labels join the lines in QS-10A.

**Reuse, at its audit status.** `Patterns.Analysis.Colour` (the certified twisted loop: `harmonic_twisted_iff`,
LEAN-3 V row C.SPECT.return, and its helper `mh_refl`; `directional_sums`, `term_nonneg` and the coefficient carrier
`FEModes`; `chart_return_iff`, C.LIFT.return) and `Patterns.Finite.Algebra` (`colour_cone`, C.CONE.scalar), read by
the independent audit LEAN-3. The same rational arithmetic as the three-line values is
`Patterns.Finite.Algebra.three_harmonics` (C.SPLIT.three) and of the `k`-line wave `k_harmonics` (C.SPLIT.k); the
amplitude scaling is `no_least_action` (C.LIFT.noleast) on coefficients; the room for five signed values at zero
total colour (I-index row 25) is `band_signed_action` with `sixth_compensates` (C.SPLIT.five), not part of this
step's card.
`Pilot.Closed.colour_fibre_function_space_goal_closed` closes the goal
`Patterns.Analysis.Targets.colour_fibre_function_space_goal`, whose statement LEAN-3 read; the pilot's own closures,
splits and leaf proofs are kernel-checked with standard axioms only and unread by an independent audit,
**provisional** by `PILOT_BRIEF.md` ("until then every closure of the pilot is provisional"). The definitions of
`Quarks.Core.Types.Colour` agree with the upstream ones up to unfolding (`band b = mh b`, `reflectBand = refl`).

**The stop.** The colour whole-packet closing (`III-up.md` section III-14 and Appendix D, D4; `I-col.md`,
"Testing the possible phase closing"): the leaf `Leaf.complete_packet_closing` (kind R) states the missing
comparison in the wave's variables, with its domain, its compared cycle and its positive action unit. The
candidate test of section III-14 is proved as mathematics (`Lemma.candidate_test`, `Lemma.candidate_waves`);
nothing rests on it.

**Separation.** The free separation force and work of two separately prepared wholes are zero
(`Closed.free_separation_closed`, `Lemma.free_separation_work`); the content is the UNTRACED absence of `R` and
`Ẋ_i` from `S_C` (CC-P01-P03). By rule 7 this decides nothing against the premise of the author's question, that a
force arises from charge on separation, nor against his words on separation (HINT, 16 November 2026, `msg_114`,
OPL-0110; no ruling ID was supplied): "Here's how it could work for charge... When combined, destructive
interference occurse to cancel out the stading waves in an interal space WITHOUT a projections onto the space that
gives gravity and (m3,1). When you separate it, the particles start having a projection into an internal space that
is effected by gravity (m3,1). This is a way that potential energy could have a mass equivalent of it's energy. Does
this make logical sense?", nor against items 4 and 5 of his unification passage (HINT, 27 November 2026; no ruling ID was
supplied): "4. Show how the overap causes the square low for gravity, and the electrostatic force - this is a
consequence from the internal space for each" and "5. Show how the strong and weak nuclear force arise form the
overlap (curvature in the internal dimensions)." The conflict is reported as those hints against the missing
separation dependence, the relative-support interaction `U_bind(R, ...)` (`III-up.md` Appendix D, D7).

No step here constructs, tests or uses a Collapse. Contact with general relativity, comparison only: none for the
band spectrum, the three-line readings, the reflection, the occupied zero, the bound and the free separation (no
external coordinate, metric or horizon). `Lemma.clock_registration` touches general relativity's premise of one
proper time for every clock of a body, whatever its constitution (the universality of the gravitational redshift;
comparison only): every colour action reading (`J_m`, `J_C`, `J_*` and the trial counts) is the same at every
registration `f_C`, so none rests on that premise; the energies scale by `f_C`, and the premise would make the
registrations of the separate spaces change together, which no conservation argument here supplies (III-09
registers each `f_a` separately); the burden is on that premise. The observation that would decide: the ratio of a
directionally resolved colour-line frequency to another internal frequency of one tagged whole at two potentials or
two velocities; no colour frequency has been measured (manuscript section 2.2).
-/

namespace Quarks.Up.Colour

open Real Quarks.Core.Types.Colour

/-! ## Definitions: the free wave on the marked loop and its readings by quadrature -/

/-- The angular frequency `ω_m = ν|m|` of the line in band `b` (`m = b + 1/2`; manuscript section 2.2). -/
noncomputable def lineFreq (ν : ℝ) (b : ℤ) : ℝ := ν * |band b|

/-- Free evolution of the directed coefficients, `a_m ↦ e^{−iω_mτ} a_m` (`I-col.md`, "The complete free
solution": `F(θ, τ) = Σ_m a_m e^{imθ − iω_mτ}`). -/
noncomputable def evolve (ν τ : ℝ) (a : ℤ → ℂ) (b : ℤ) : ℂ :=
  Complex.exp (((-(lineFreq ν b * τ)) : ℝ) * Complex.I) * a b

/-- The directed sum `F(θ) = Σ_{b∈S} c_b e^{i m_b θ}` of a finite set of lines. -/
noncomputable def dsum (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ b ∈ S, c b * Complex.exp (((band b * θ : ℝ) : ℂ) * Complex.I)

/-- The real function `√2 Re F(θ)` on the loop. -/
noncomputable def loopFn (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) : ℝ := √2 * (dsum S c θ).re

/-- The free wave `w(θ, τ) = √2 Re Σ_{b∈S} a_m e^{i(mθ − ω_mτ)}` on the marked loop (`I-col.md`, "The complete
free solution": `w = √2 Re F`). -/
noncomputable def wave (ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ θ : ℝ) : ℝ := loopFn S (evolve ν τ a) θ

/-- The directed coefficients of the velocity, `−iω_m A_m(τ)`. -/
noncomputable def velC (ν τ : ℝ) (a : ℤ → ℂ) (b : ℤ) : ℂ :=
  -(Complex.I * (lineFreq ν b : ℂ)) * evolve ν τ a b

/-- The directed coefficients of the slope, `i m A_m(τ)`. -/
noncomputable def slopeC (ν τ : ℝ) (a : ℤ → ℂ) (b : ℤ) : ℂ :=
  Complex.I * (band b : ℂ) * evolve ν τ a b

/-- The velocity `p = ∂_τ w` (the derivative is `Lemma.wave_hasDerivAt_time`). -/
noncomputable def vel (ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ θ : ℝ) : ℝ := loopFn S (velC ν τ a) θ

/-- The slope `w_θ = ∂_θ w` (the derivative is `Lemma.wave_hasDerivAt_angle`). -/
noncomputable def slope (ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ θ : ℝ) : ℝ := loopFn S (slopeC ν τ a) θ

/-- The directed coefficients of the curvature `w_θθ`, `−m² A_m(τ)`. -/
noncomputable def curvC (ν τ : ℝ) (a : ℤ → ℂ) (b : ℤ) : ℂ := -((band b : ℂ) ^ 2) * evolve ν τ a b

/-- The energy on the loop, `E_C = ∫ (M/2)(p² + ν²w_θ²) dμ`, `dμ = dθ/2π` (`I-col.md`, "The return, the action
and the two currents": `h = (M/2)(p² + ν²w_θ²)`, `E_C = ∫ h dμ`). -/
noncomputable def loopEnergy (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ : ℝ) : ℝ :=
  M / 2 * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (vel ν S a τ θ ^ 2 + ν ^ 2 * slope ν S a τ θ ^ 2))

/-- The signed directional reading on the loop, `J_C = ∫ j dμ`, `j = −M p w_θ` (`I-col.md`, the same passage:
the signed density of the active rotation of the argument). -/
noncomputable def loopReading (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ : ℝ) : ℝ :=
  1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), -(M * vel ν S a τ θ * slope ν S a τ θ)

/-- The positive-direction energy `E₊ = (M/4) ∫ (p − νw_θ)² dμ` (`I-col.md`, (3)). -/
noncomputable def loopPlus (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ : ℝ) : ℝ :=
  M / 4 * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (vel ν S a τ θ - ν * slope ν S a τ θ) ^ 2)

/-- The negative-direction energy `E₋ = (M/4) ∫ (p + νw_θ)² dμ` (`I-col.md`, (3)). -/
noncomputable def loopMinus (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ : ℝ) : ℝ :=
  M / 4 * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (vel ν S a τ θ + ν * slope ν S a τ θ) ^ 2)

/-- The directed coefficients of `p − νw_θ`: `−2iω_m A_m(τ)` on the positive bands and zero on the negative ones
(a wave travelling in the positive direction has `p = −νw_θ`; `I-col.md`, (3)). -/
noncomputable def plusC (ν τ : ℝ) (a : ℤ → ℂ) (b : ℤ) : ℂ :=
  if 0 ≤ b then -(2 * Complex.I * (lineFreq ν b : ℂ)) * evolve ν τ a b else 0

/-- The directed coefficients of `p + νw_θ`: zero on the positive bands and `−2iω_m A_m(τ)` on the negative
ones. -/
noncomputable def minusC (ν τ : ℝ) (a : ℤ → ℂ) (b : ℤ) : ℂ :=
  if 0 ≤ b then 0 else -(2 * Complex.I * (lineFreq ν b : ℂ)) * evolve ν τ a b

/-- The directed coefficients of the three-line wave of the prepared proton (`III-up.md` section III-09, the colour
row): lines `m = 1/2, 3/2, 5/2` (bands `0, 1, 2`), `a_m = e^{iφ_m}/(√24 m)`, phases `(0, π/2, π)`. -/
noncomputable def threeLine (b : ℤ) : ℂ :=
  if b = 0 then (1 / (√24 * (1/2)) : ℝ)
  else if b = 1 then Complex.exp ((π / 2 : ℝ) * Complex.I) * ((1 / (√24 * (3/2)) : ℝ) : ℂ)
  else if b = 2 then Complex.exp ((π : ℝ) * Complex.I) * ((1 / (√24 * (5/2)) : ℝ) : ℂ)
  else 0

/-- The bands `0, …, k − 1` of a wave of `k` positive lines. -/
def kLines (k : ℕ) : Finset ℤ := (Finset.range k).image (fun n : ℕ => (n : ℤ))

/-- The directed coefficients `a_m = 1/(√(8k) m)` of `k` positive lines that carry, in the declared units, the
same whole reading as the three-line wave (`k = 3` gives its moduli; manuscript section 2.2, "The match": "their
number can be changed while the whole reading stays the same"). -/
noncomputable def kLine (k : ℕ) (b : ℤ) : ℂ := ((1 / (√(8 * k) * band b) : ℝ) : ℂ)

/-- The positive action of a finite set of lines, `𝓘_C = Σ_m Mω_m|a_m|²` (`I-col.md`, (7): `b_m = √(Mω_m) a_m`,
`𝓘_C = Σ_m |b_m|²`). -/
noncomputable def waveAction (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) : ℝ :=
  ∑ b ∈ S, M * lineFreq ν b * ‖a b‖ ^ 2

/-- The band-neutral pair of the program's block 7: a positive line in band `0` and its reflected line in band
`−1` with equal coefficients `1/(√24 · 1/2)` (`III-up.md` section III-29, "Cancellation"). -/
noncomputable def neutralPair (b : ℤ) : ℂ :=
  if b = 0 ∨ b = -1 then ((1 / (√24 * (1/2)) : ℝ) : ℂ) else 0

/-! ## Lemmas: mathematics on the colour Form (no premise) -/

namespace Lemma

/-- The marked reflection reverses the band value, `m(−b − 1) = −m(b)`. By name from the certified
`Patterns.Analysis.Colour.mh_refl` (`band = mh`, `reflectBand = refl` by definition). -/
theorem band_reflect (b : ℤ) : band (reflectBand b) = -band b :=
  Patterns.Analysis.Colour.mh_refl b

/-- The marked reflection on bands is an involution. -/
theorem reflectBand_reflectBand (b : ℤ) : reflectBand (reflectBand b) = b := by
  unfold reflectBand; ring

/-- The marked reflection on bands is injective. -/
theorem reflectBand_injective : Function.Injective reflectBand := fun x y h => by
  unfold reflectBand at h; omega

/-- A band is positive exactly when its index is nonnegative; there is no zero band. -/
theorem band_pos_iff (b : ℤ) : 0 < band b ↔ 0 ≤ b := by
  unfold band
  constructor
  · intro h
    by_contra hb
    have : (b:ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    linarith
  · intro h
    have : (0:ℝ) ≤ b := by exact_mod_cast h
    linarith

/-- A negative index gives a negative band. -/
theorem band_neg_of_neg (b : ℤ) (hb : b < 0) : band b < 0 := by
  unfold band
  have : (b:ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
  linarith

/-- The line reading in the form `ν J_m = sgn(m) E_m` (`I-col.md`, (4)). -/
theorem nu_lineJ (M ν : ℝ) (b : ℤ) (z : ℂ) :
    ν * lineJ M ν b z = if 0 ≤ b then lineE M ν b z else -lineE M ν b z := by
  unfold lineJ lineE
  split_ifs with h
  · rw [abs_of_pos ((band_pos_iff b).2 h)]; ring
  · rw [abs_of_neg (band_neg_of_neg b (by omega))]; ring

/-- Each line saturates the directional bound, `ν|J_m| = E_m` for `M, ν ≥ 0`. -/
theorem nu_abs_lineJ (M ν : ℝ) (hM : 0 ≤ M) (hν : 0 ≤ ν) (b : ℤ) (z : ℂ) :
    ν * |lineJ M ν b z| = lineE M ν b z := by
  unfold lineJ lineE
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hM, abs_of_nonneg hν, abs_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖z‖ ^ 2)]
  have : |band b| * |band b| = band b ^ 2 := by rw [← sq, sq_abs]
  calc ν * (M * ν * |band b| * |band b| * ‖z‖ ^ 2) = M * ν ^ 2 * (|band b| * |band b|) * ‖z‖ ^ 2 := by ring
    _ = M * (ν * band b) ^ 2 * ‖z‖ ^ 2 := by rw [this]; ring

/-- A line energy is nonnegative for `M ≥ 0`. -/
theorem lineE_nonneg (M ν : ℝ) (hM : 0 ≤ M) (b : ℤ) (z : ℂ) : 0 ≤ lineE M ν b z := by
  unfold lineE; positivity

/-- The reflected line has the opposite reading, `J_{−m} = −J_m` at the same coefficient. -/
theorem lineJ_reflect (M ν : ℝ) (b : ℤ) (z : ℂ) : lineJ M ν (reflectBand b) z = -lineJ M ν b z := by
  unfold lineJ; rw [band_reflect, abs_neg]; ring

/-- The reflected line has the same energy, `E_{−m} = E_m` at the same coefficient. -/
theorem lineE_reflect (M ν : ℝ) (b : ℤ) (z : ℂ) : lineE M ν (reflectBand b) z = lineE M ν b z := by
  unfold lineE; rw [band_reflect]; ring

/-- Free evolution changes each directed coefficient by a phase only, `|e^{−iω_mτ} a_m| = |a_m|`. -/
theorem norm_evolve (ν τ : ℝ) (a : ℤ → ℂ) (b : ℤ) : ‖evolve ν τ a b‖ = ‖a b‖ := by
  unfold evolve; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Persistence.** Every line energy and every line reading, and so `E_C`, `J_C` and the trial count, are
unchanged by free evolution at every clock reading (`I-col.md`: "Each `a_m` acquires only a phase under free
evolution, so each `E_m` persists"). -/
theorem persistence (M ν τ : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) :
    waveE M ν S (evolve ν τ a) = waveE M ν S a ∧ waveJ M ν S (evolve ν τ a) = waveJ M ν S a ∧
      (∀ b, lineE M ν b (evolve ν τ a b) = lineE M ν b (a b) ∧
        lineJ M ν b (evolve ν τ a b) = lineJ M ν b (a b)) := by
  refine ⟨?_, ?_, fun b => ?_⟩
  · unfold waveE lineE; exact Finset.sum_congr rfl fun b _ => by rw [norm_evolve]
  · unfold waveJ lineJ; exact Finset.sum_congr rfl fun b _ => by rw [norm_evolve]
  · unfold lineE lineJ; rw [norm_evolve]; exact ⟨rfl, rfl⟩

/-- The two equalities of the directional energies, which need no sign of `M`: `E_C = E₊ + E₋` and
`νJ_C = E₊ − E₋`, with `E₊ = Σ_{m>0} E_m` and `E₋ = Σ_{m<0} E_m`. -/
theorem directional_split (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) :
    waveE M ν S a = (∑ b ∈ S.filter (fun b => 0 ≤ b), lineE M ν b (a b)) +
        (∑ b ∈ S.filter (fun b => ¬ 0 ≤ b), lineE M ν b (a b)) ∧
      ν * waveJ M ν S a = (∑ b ∈ S.filter (fun b => 0 ≤ b), lineE M ν b (a b)) -
        (∑ b ∈ S.filter (fun b => ¬ 0 ≤ b), lineE M ν b (a b)) := by
  constructor
  · unfold waveE; rw [Finset.sum_filter_add_sum_filter_not]
  · unfold waveJ
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not S (fun b => 0 ≤ b), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun b hb => by
        rw [nu_lineJ, ite_eq_left (Finset.mem_filter.1 hb).2]
    · exact Finset.sum_congr rfl fun b hb => by
        rw [nu_lineJ, ite_eq_right (Finset.mem_filter.1 hb).2]

/-- **The directional energies.** With `E₊ = Σ_{m>0} E_m` and `E₋ = Σ_{m<0} E_m`: `E_C = E₊ + E₋`,
`νJ_C = E₊ − E₋`, and both are nonnegative for `M ≥ 0` (manuscript section 2.2: "The energy splits into the two
directions as `E_± = (E ± ν_C J_C)/2`. Both parts are nonnegative"; `I-col.md`, (3) and (4)). -/
theorem directional_energies (M ν : ℝ) (hM : 0 ≤ M) (S : Finset ℤ) (a : ℤ → ℂ) :
    waveE M ν S a = (∑ b ∈ S.filter (fun b => 0 ≤ b), lineE M ν b (a b)) +
        (∑ b ∈ S.filter (fun b => ¬ 0 ≤ b), lineE M ν b (a b)) ∧
      ν * waveJ M ν S a = (∑ b ∈ S.filter (fun b => 0 ≤ b), lineE M ν b (a b)) -
        (∑ b ∈ S.filter (fun b => ¬ 0 ≤ b), lineE M ν b (a b)) ∧
      0 ≤ ∑ b ∈ S.filter (fun b => 0 ≤ b), lineE M ν b (a b) ∧
      0 ≤ ∑ b ∈ S.filter (fun b => ¬ 0 ≤ b), lineE M ν b (a b) :=
  ⟨(directional_split M ν S a).1, (directional_split M ν S a).2,
    Finset.sum_nonneg fun b _ => lineE_nonneg M ν hM b _,
    Finset.sum_nonneg fun b _ => lineE_nonneg M ν hM b _⟩

/-- **Every reading in the cone is a wave.** For `M, ν > 0` and any `E, J` with `ν|J| ≤ E`, a positive line in
band `0` and a negative line in band `−1` realize `E_C = E` and `J_C = J` (manuscript section 2.2, "The match":
"Choosing the two directional amplitudes from `E_±` gives a wave for every `J_C` in `[−E/ν_C, E/ν_C]`"). The
directional energies are those of the certified `Patterns.Finite.Algebra.colour_cone`. -/
theorem cone_realized (M ν : ℝ) (hM : 0 < M) (hν : 0 < ν) (E J : ℝ) (h : ν * |J| ≤ E) :
    ∃ a : ℤ → ℂ, waveE M ν {0, -1} a = E ∧ waveJ M ν {0, -1} a = J := by
  obtain ⟨ep, em, hp, hm, hs, hd⟩ := (Patterns.Finite.Algebra.colour_cone ν E J hν).2 h
  have hk : 0 < M * (ν * (1/2)) ^ 2 := by positivity
  set p : ℝ := √(ep / (M * (ν * (1/2)) ^ 2)) with hpdef
  set q : ℝ := √(em / (M * (ν * (1/2)) ^ 2)) with hqdef
  have hp2 : p ^ 2 = ep / (M * (ν * (1/2)) ^ 2) := Real.sq_sqrt (div_nonneg hp hk.le)
  have hq2 : q ^ 2 = em / (M * (ν * (1/2)) ^ 2) := Real.sq_sqrt (div_nonneg hm hk.le)
  have eP : lineE M ν 0 (p : ℂ) = ep := by
    unfold lineE band
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hp2]
    push_cast; field_simp; ring
  have eQ : lineE M ν (-1) (q : ℂ) = em := by
    unfold lineE band
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hq2]
    push_cast; field_simp; ring
  have jP : ν * lineJ M ν 0 (p : ℂ) = ep := by rw [nu_lineJ, ite_eq_left le_rfl, eP]
  have jQ : ν * lineJ M ν (-1) (q : ℂ) = -em := by rw [nu_lineJ, ite_eq_right (by decide), eQ]
  refine ⟨fun b => if b = 0 then (p : ℂ) else (q : ℂ), ?_, ?_⟩
  · unfold waveE
    rw [Finset.sum_pair (by decide)]
    simp only [ite_true, show ((-1 : ℤ) = 0) ↔ False by decide, ite_false]
    rw [eP, eQ, hs]
  · unfold waveJ
    rw [Finset.sum_pair (by decide)]
    simp only [ite_true, show ((-1 : ℤ) = 0) ↔ False by decide, ite_false]
    have : ν * (lineJ M ν 0 (p : ℂ) + lineJ M ν (-1) (q : ℂ)) = ν * J := by
      rw [mul_add, jP, jQ, ← hd]; ring
    exact mul_left_cancel₀ hν.ne' this

/-- **A line at trial count `1/3`.** For `M, ν > 0`, a line whose trial count is `J_m/J_* = 1/3` is a positive
line of energy `E_m = νJ_*/3`; its reflected line has trial count `−1/3` at the same energy (`III-up.md`
section III-22, the colour row: "Positive line in band `h`, trial count `+1/3`, `E_h = νJ_*/3`"; "Negative line in
band `h`, trial count `−1/3`, same energy"). -/
theorem line_trial_count (M ν : ℝ) (hM : 0 < M) (hν : 0 < ν) (b : ℤ) (z : ℂ)
    (h : lineJ M ν b z / trialUnit M ν = 1 / 3) :
    0 ≤ b ∧ lineE M ν b z = ν * trialUnit M ν / 3 ∧
      lineJ M ν (reflectBand b) z / trialUnit M ν = -(1 / 3) ∧
      lineE M ν (reflectBand b) z = ν * trialUnit M ν / 3 := by
  have hT : 0 < trialUnit M ν := by unfold trialUnit; positivity
  have hJ : lineJ M ν b z = trialUnit M ν / 3 := by
    field_simp at h; linarith
  have hb : 0 ≤ b := by
    by_contra hb
    have h1 := nu_lineJ M ν b z
    rw [ite_eq_right hb, hJ] at h1
    have h2 := lineE_nonneg M ν hM.le b z
    have : 0 < ν * (trialUnit M ν / 3) := by positivity
    linarith
  have hE : lineE M ν b z = ν * trialUnit M ν / 3 := by
    have h1 := nu_lineJ M ν b z
    rw [ite_eq_left hb, hJ] at h1
    linarith
  refine ⟨hb, hE, ?_, ?_⟩
  · rw [lineJ_reflect, hJ]; field_simp
  · rw [lineE_reflect, hE]

/-- **The clock registration.** On the clock `T` with `dτ = f dT`, `f > 0`, the substitution of `III-up.md`
section III-09 ("Internal clocks", `L_T`) gives the colour action `(M/2)∫dτ∫(p² − ν²w_θ²)dμ` the constants `M/f`
and `fν`, with the directed coefficients unchanged (`p̂/ω_m` is); the statement evaluates the readings at those
constants: every line reading `J_m` and the trial unit are unchanged and every energy scales by `f` (III-09: "every
action-type reading is unchanged: ... the colour `J_m`"; "Energies and frequencies scale by `f_a`"). It touches
general relativity's premise of one proper time for every clock of a body (comparison only; see the module
header): no colour action reading rests on the registration. -/
theorem clock_registration (M ν f : ℝ) (hf : f ≠ 0) (b : ℤ) (z : ℂ) :
    lineJ (M / f) (f * ν) b z = lineJ M ν b z ∧ lineE (M / f) (f * ν) b z = f * lineE M ν b z ∧
      trialUnit (M / f) (f * ν) = trialUnit M ν := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lineJ; field_simp
  · unfold lineE; field_simp
  · unfold trialUnit; field_simp

/-- **Self-conjugacy of the band-neutral pair.** For coefficients supported on the bands `0` and `−1`, the marked
reflection maps the pair to itself exactly when its two lines have equal coefficients, `a_{1/2} = a_{−1/2}`
(`III-up.md` section III-29, "Self-conjugate neutral wholes": "the band-neutral pair is mapped to itself by the
marked reflection when its two lines have equal coefficients"). -/
theorem self_conjugate_pair (a : ℤ → ℂ) (ha : ∀ b, b ≠ 0 → b ≠ -1 → a b = 0) :
    reflectCoeff a = a ↔ a 0 = a (-1) := by
  constructor
  · intro h
    have := congrFun h (-1)
    simp only [reflectCoeff, reflectBand] at this
    norm_num at this
    exact this
  · intro h
    funext b
    simp only [reflectCoeff, reflectBand]
    by_cases h0 : b = 0
    · subst h0; norm_num; exact h.symm
    by_cases h1 : b = -1
    · subst h1; norm_num; exact h
    rw [ha b h0 h1, ha (-b - 1) (by omega) (by omega)]

/-- **The free separation work is zero.** For two separately prepared wholes, the work of the free separation
force `F_R = −∂_R(E_{C,1} + E_{C,2})` over every interval of the separation `R` is zero, `W_sep^free = 0`
(`III-up.md` section III-12, "Two separately prepared wholes", the second of its three equalities; the frozen
target UP-T08-FREE states the first; the third, `∂L_C/∂Ẋ_i = 0`, is the same absence of an external argument). -/
theorem free_separation_work (M ν : ℝ) (S₁ S₂ : Finset ℤ) (a₁ a₂ : ℤ → ℂ) (R₀ R₁ : ℝ) :
    ∫ R in R₀..R₁, -deriv (fun _ : ℝ => waveE M ν S₁ a₁ + waveE M ν S₂ a₂) R = 0 := by
  simp

/-- **The candidate test of section III-14, as mathematics.** The return multiplier `e^{2πix}` of a trial count
`x` is `1` exactly at an integer. So a lone line (`±1/3`) fails and three lines of one direction (`±1`) and a line
with its reflected line (`0`) pass (`III-up.md` section III-14, "The colour counterpart, as a test of a
candidate": "This is an implication of a premise that does not exist; it is kept as the test that a colour
Granularity would have to pass, and nothing rests on it"). -/
theorem candidate_test :
    (∀ x : ℝ, Complex.exp (2 * π * Complex.I * (x : ℂ)) = 1 ↔ ∃ k : ℤ, x = k) ∧
      Complex.exp (2 * π * Complex.I * ((1 / 3 : ℝ) : ℂ)) ≠ 1 ∧
      Complex.exp (2 * π * Complex.I * ((-(1 / 3) : ℝ) : ℂ)) ≠ 1 ∧
      Complex.exp (2 * π * Complex.I * ((1 : ℝ) : ℂ)) = 1 ∧
      Complex.exp (2 * π * Complex.I * ((-1 : ℝ) : ℂ)) = 1 ∧
      Complex.exp (2 * π * Complex.I * ((0 : ℝ) : ℂ)) = 1 := by
  have key : ∀ x : ℝ, Complex.exp (2 * π * Complex.I * (x : ℂ)) = 1 ↔ ∃ k : ℤ, x = k := by
    intro x
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hI : (2 * π * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (x : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hI; rw [hn]; ring
      exact_mod_cast this
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
  refine ⟨key, ?_, ?_, (key 1).2 ⟨1, by norm_num⟩, (key (-1)).2 ⟨-1, by norm_num⟩,
    (key 0).2 ⟨0, by norm_num⟩⟩
  · rw [Ne, key]
    rintro ⟨k, hk⟩
    have h3 : (3 * k : ℝ) = 1 := by linarith
    have : (3 * k : ℤ) = 1 := by exact_mod_cast h3
    omega
  · rw [Ne, key]
    rintro ⟨k, hk⟩
    have h3 : (3 * k : ℝ) = -1 := by linarith
    have : (3 * k : ℤ) = -1 := by exact_mod_cast h3
    omega

/-- The squared modulus of a directed coefficient `e^{iφ}/(√24 m)`, `1/(24 m²)`. -/
theorem norm_sq_line (φ m : ℝ) :
    ‖Complex.exp ((φ : ℂ) * Complex.I) * ((1 / (√24 * m) : ℝ) : ℂ)‖ ^ 2 = 1 / (24 * m ^ 2) := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 24)]
  ring

/-- The line values of the three-line wave in the declared units `M = 1`, `ν = 2`: each `E_m = 1/6`,
`J_m = 1/12` (`III-up.md` section III-09; the program, block 7: `Em = (ν m)²|a|²`, `Jm = Em/ν`), computed from
the phases and moduli of the coefficients. The same arithmetic over `ℚ` is the certified
`Patterns.Finite.Algebra.three_harmonics` (C.SPLIT.three). -/
theorem three_line_values :
    lineE 1 2 0 (threeLine 0) = 1/6 ∧ lineJ 1 2 0 (threeLine 0) = 1/12 ∧
      lineE 1 2 1 (threeLine 1) = 1/6 ∧ lineJ 1 2 1 (threeLine 1) = 1/12 ∧
      lineE 1 2 2 (threeLine 2) = 1/6 ∧ lineJ 1 2 2 (threeLine 2) = 1/12 := by
  have h0 : ‖threeLine 0‖ ^ 2 = 1 / (24 * (1/2) ^ 2) := by
    have : threeLine 0 = Complex.exp (((0:ℝ) : ℂ) * Complex.I) * ((1 / (√24 * (1/2)) : ℝ) : ℂ) := by
      unfold threeLine; rw [ite_eq_left rfl]; simp
    rw [this, norm_sq_line 0 (1/2)]
  have h1 : ‖threeLine 1‖ ^ 2 = 1 / (24 * (3/2) ^ 2) := by
    have : threeLine 1 = Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) * ((1 / (√24 * (3/2)) : ℝ) : ℂ) := by
      unfold threeLine; rw [ite_eq_right (by decide), ite_eq_left rfl]
    rw [this, norm_sq_line _ (3/2)]
  have h2 : ‖threeLine 2‖ ^ 2 = 1 / (24 * (5/2) ^ 2) := by
    have : threeLine 2 = Complex.exp (((π : ℝ) : ℂ) * Complex.I) * ((1 / (√24 * (5/2)) : ℝ) : ℂ) := by
      unfold threeLine; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    rw [this, norm_sq_line _ (5/2)]
  unfold lineE lineJ band
  rw [h0, h1, h2]
  norm_num [abs_of_pos]

/-- The line values of the band-neutral pair in the declared units: `E_{±1/2} = 1/6`, `J_{±1/2} = ±1/12`. -/
theorem neutral_pair_values :
    lineE 1 2 0 (neutralPair 0) = 1/6 ∧ lineJ 1 2 0 (neutralPair 0) = 1/12 ∧
      lineE 1 2 (-1) (neutralPair (-1)) = 1/6 ∧ lineJ 1 2 (-1) (neutralPair (-1)) = -(1/12) := by
  have hc : ‖((1 / (√24 * (1/2)) : ℝ) : ℂ)‖ ^ 2 = 1 / (24 * (1/2) ^ 2) := by
    have := norm_sq_line 0 (1/2)
    simpa using this
  have h0 : ‖neutralPair 0‖ ^ 2 = 1 / (24 * (1/2) ^ 2) := by
    unfold neutralPair; rw [ite_eq_left (Or.inl rfl)]; exact hc
  have h1 : ‖neutralPair (-1)‖ ^ 2 = 1 / (24 * (1/2) ^ 2) := by
    unfold neutralPair; rw [ite_eq_left (Or.inr rfl)]; exact hc
  unfold lineE lineJ band
  rw [h0, h1]
  norm_num [abs_of_pos, abs_of_neg]

/-! ### The wave on the loop: its sign return, its derivatives and its free equation -/

/-- A half-integral harmonic changes sign on one circuit, `e^{im(θ+2π)} = −e^{imθ}`. By name from the certified
`Patterns.Analysis.Colour.harmonic_twisted_iff` at `m = b + 1/2`. -/
theorem exp_band_twist (b : ℤ) (θ : ℝ) :
    Complex.exp (((band b * (θ + 2 * π) : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (((band b * θ : ℝ) : ℂ) * Complex.I) :=
  (Patterns.Analysis.Colour.harmonic_twisted_iff (band b)).2 ⟨b, rfl⟩ θ

/-- The directed sum changes sign on one circuit. -/
theorem dsum_twist (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) : dsum S c (θ + 2 * π) = -dsum S c θ := by
  unfold dsum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [exp_band_twist]; ring

/-- **The sign return (CC-P01's Form).** Every real loop function `√2 Re F` changes sign on one circuit,
`w(θ + 2π) = −w(θ)`. -/
theorem loopFn_twist (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) : loopFn S c (θ + 2 * π) = -loopFn S c θ := by
  unfold loopFn; rw [dsum_twist, Complex.neg_re]; ring

/-- The directed sum is additive in its coefficients. -/
theorem dsum_add (S : Finset ℤ) (c d : ℤ → ℂ) (θ : ℝ) :
    dsum S (fun b => c b + d b) θ = dsum S c θ + dsum S d θ := by
  unfold dsum; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The directed sum is homogeneous in its coefficients. -/
theorem dsum_smul (S : Finset ℤ) (r : ℂ) (c : ℤ → ℂ) (θ : ℝ) :
    dsum S (fun b => r * c b) θ = r * dsum S c θ := by
  unfold dsum; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The real loop function is additive in its coefficients. -/
theorem loopFn_add (S : Finset ℤ) (c d : ℤ → ℂ) (θ : ℝ) :
    loopFn S (fun b => c b + d b) θ = loopFn S c θ + loopFn S d θ := by
  unfold loopFn; rw [dsum_add, Complex.add_re]; ring

/-- The real loop function is homogeneous under real scalars. -/
theorem loopFn_smul (S : Finset ℤ) (r : ℝ) (c : ℤ → ℂ) (θ : ℝ) :
    loopFn S (fun b => (r : ℂ) * c b) θ = r * loopFn S c θ := by
  unfold loopFn; rw [dsum_smul, Complex.re_ofReal_mul]; ring

/-- The real loop function is continuous on the loop. -/
theorem loopFn_continuous (S : Finset ℤ) (c : ℤ → ℂ) : Continuous fun θ => loopFn S c θ := by
  unfold loopFn dsum; fun_prop

/-- A real part of a differentiable complex curve, scaled by `√2`, is differentiable. -/
theorem re_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => √2 * (f y).re) (√2 * f'.re) x := by
  have h2 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt x h
  have h3 : HasDerivAt (fun y => (f y).re) f'.re x := by simpa [Function.comp_def] using h2
  exact h3.const_mul √2

/-- The angle derivative of the directed sum, `∂_θ F = Σ i m_b c_b e^{i m_b θ}`. -/
theorem dsum_hasDerivAt_angle (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) :
    HasDerivAt (fun y => dsum S c y) (dsum S (fun b => Complex.I * (band b : ℂ) * c b) θ) θ := by
  unfold dsum
  apply HasDerivAt.fun_sum
  intro b _
  have h1 : HasDerivAt (fun y : ℝ => ((band b * y : ℝ) : ℂ) * Complex.I) ((band b : ℂ) * Complex.I) θ := by
    have := (((hasDerivAt_id θ).const_mul (band b)).ofReal_comp).mul_const Complex.I
    simpa using this
  have h2 := h1.cexp.const_mul (c b)
  convert h2 using 1
  ring

/-- The angle derivative of a real loop function is the loop function of the coefficients `i m_b c_b`. -/
theorem loopFn_hasDerivAt_angle (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) :
    HasDerivAt (fun y => loopFn S c y) (loopFn S (fun b => Complex.I * (band b : ℂ) * c b) θ) θ :=
  re_hasDerivAt (dsum_hasDerivAt_angle S c θ)

/-- The clock derivative of a free directed coefficient, `∂_τ (e^{−iω_mτ} a_m) = −iω_m e^{−iω_mτ} a_m`. -/
theorem evolve_hasDerivAt (ν τ : ℝ) (a : ℤ → ℂ) (b : ℤ) :
    HasDerivAt (fun t => evolve ν t a b) (velC ν τ a b) τ := by
  unfold velC evolve
  have h1 : HasDerivAt (fun t : ℝ => (((-(lineFreq ν b * t)) : ℝ) : ℂ) * Complex.I)
      ((((-(lineFreq ν b)) : ℝ) : ℂ) * Complex.I) τ := by
    have := ((((hasDerivAt_id τ).const_mul (lineFreq ν b)).neg).ofReal_comp).mul_const Complex.I
    simpa using this
  have h2 := h1.cexp.mul_const (a b)
  convert h2 using 1
  push_cast; ring

/-- The clock derivative of a real loop function whose coefficients evolve freely. -/
theorem loopFn_hasDerivAt_time (S : Finset ℤ) (k : ℤ → ℂ) (ν τ θ : ℝ) (a : ℤ → ℂ) :
    HasDerivAt (fun t => loopFn S (fun b => k b * evolve ν t a b) θ)
      (loopFn S (fun b => k b * velC ν τ a b) θ) τ := by
  apply re_hasDerivAt
  unfold dsum
  apply HasDerivAt.fun_sum
  intro b _
  exact ((evolve_hasDerivAt ν τ a b).const_mul (k b)).mul_const _

/-- **The velocity is the clock derivative of the wave**, `p = ∂_τ w`. -/
theorem wave_hasDerivAt_time (ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ θ : ℝ) :
    HasDerivAt (fun t => wave ν S a t θ) (vel ν S a τ θ) τ := by
  have h := loopFn_hasDerivAt_time S (fun _ => 1) ν τ θ a
  simp only [one_mul] at h
  exact h

/-- **The slope is the angle derivative of the wave**, `w_θ = ∂_θ w`. -/
theorem wave_hasDerivAt_angle (ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ θ : ℝ) :
    HasDerivAt (fun y => wave ν S a τ y) (slope ν S a τ θ) θ :=
  loopFn_hasDerivAt_angle S (evolve ν τ a) θ

/-- **The sign return of the wave, its velocity and its slope** (CC-P01's Form: the real value bundle
`(θ, y) ∼ (θ + 2π, −y)`; `I-col.md`: "For smooth data `w, p, w_θ` change sign at the seam"). -/
theorem wave_twisted (ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ θ : ℝ) :
    wave ν S a τ (θ + 2 * π) = -wave ν S a τ θ ∧ vel ν S a τ (θ + 2 * π) = -vel ν S a τ θ ∧
      slope ν S a τ (θ + 2 * π) = -slope ν S a τ θ :=
  ⟨loopFn_twist _ _ _, loopFn_twist _ _ _, loopFn_twist _ _ _⟩

/-- **The free equation (CC-P02's Form at zero drive).** The wave of every finite set of lines solves
`p_τ = ν² w_θθ`, that is `M(p_τ − ν²w_θθ) = 0`, the equation of the action `S_C = (M/2)∫dτ∫(p² − ν²w_θ²)dμ`
with `f = 0` (`I-col.md`, "The return, the action and the two currents"). Both second derivatives are stated as
derivatives of `p` and of `w_θ`. -/
theorem free_equation (ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ θ : ℝ) :
    HasDerivAt (fun t => vel ν S a t θ) (ν ^ 2 * loopFn S (curvC ν τ a) θ) τ ∧
      HasDerivAt (fun y => slope ν S a τ y) (loopFn S (curvC ν τ a) θ) θ := by
  constructor
  · have h := loopFn_hasDerivAt_time S (fun b => -(Complex.I * (lineFreq ν b : ℂ))) ν τ θ a
    have e1 : (fun t => loopFn S (fun b => -(Complex.I * (lineFreq ν b : ℂ)) * evolve ν t a b) θ) =
        fun t => vel ν S a t θ := rfl
    rw [e1] at h
    have hc : (fun b => ((ν ^ 2 : ℝ) : ℂ) * curvC ν τ a b) =
        fun b => -(Complex.I * (lineFreq ν b : ℂ)) * velC ν τ a b := by
      funext b
      unfold curvC velC lineFreq
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      have habs : ((|band b| : ℝ) : ℂ) * ((|band b| : ℝ) : ℂ) = ((band b : ℝ) : ℂ) * ((band b : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
      push_cast
      linear_combination ((ν : ℂ) ^ 2 * evolve ν τ a b) * habs -
        ((ν : ℂ) ^ 2 * evolve ν τ a b * ((|band b| : ℝ) : ℂ) ^ 2) * hI
    rw [← loopFn_smul, hc]
    exact h
  · have h := loopFn_hasDerivAt_angle S (slopeC ν τ a) θ
    have hc : curvC ν τ a = fun b => Complex.I * (band b : ℂ) * slopeC ν τ a b := by
      funext b
      unfold curvC slopeC
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (-(((band b : ℝ) : ℂ) ^ 2) * evolve ν τ a b) * hI
    rw [hc]
    exact h

/-! ### The readings by quadrature on the loop -/

/-- The integral of an integer harmonic over one circuit, `∫₀^{2π} e^{ikθ} dθ = 2π δ_{k0}`. -/
theorem integral_exp_int (k : ℤ) :
    ∫ θ in (0:ℝ)..(2 * π), Complex.exp ((((k:ℝ) * θ : ℝ) : ℂ) * Complex.I) =
      if k = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : ((k:ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have e : (fun θ : ℝ => Complex.exp ((((k:ℝ) * θ : ℝ) : ℂ) * Complex.I)) =
        fun θ : ℝ => Complex.exp (((k:ℂ) * Complex.I) * (θ : ℂ)) := by
      funext θ; congr 1; push_cast; ring
    rw [e, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k:ℂ) * Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show (k:ℂ) * Complex.I * ((2 * π : ℝ) : ℂ) = (k:ℂ) * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

/-- `√2 Re z = (z + z̄)/√2`. -/
theorem sqrt2_re (z : ℂ) : (((√2 * z.re) : ℝ) : ℂ) = ((1 / √2 : ℝ) : ℂ) * (z + (starRingEnd ℂ) z) := by
  have hs2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  rw [Complex.ofReal_mul, Complex.re_eq_add_conj, Complex.ofReal_div, Complex.ofReal_one]
  field_simp
  linear_combination (z + (starRingEnd ℂ) z) * hs2

/-- The conjugate of a directed sum. -/
theorem conj_dsum (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) :
    (starRingEnd ℂ) (dsum S c θ) =
      ∑ b ∈ S, (starRingEnd ℂ) (c b) * Complex.exp ((((-(band b * θ)) : ℝ) : ℂ) * Complex.I) := by
  unfold dsum
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2; push_cast; ring

/-- The integrand of a twisted Fourier coefficient of a real loop function, written as integer harmonics. -/
theorem coeff_integrand (S : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) (θ : ℝ) :
    ((loopFn S c θ : ℝ) : ℂ) * Complex.exp (((-(((n:ℝ) + 1 / 2) * θ) : ℝ) : ℂ) * Complex.I) =
      (∑ b ∈ S, ((1 / √2 : ℝ) : ℂ) * c b *
          Complex.exp (((((b - n : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)) +
        ∑ b ∈ S, ((1 / √2 : ℝ) : ℂ) * (starRingEnd ℂ) (c b) *
          Complex.exp (((((-(b + n + 1) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  unfold loopFn
  rw [sqrt2_re, conj_dsum]
  unfold dsum
  rw [mul_add, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hE : Complex.exp (((band b * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(((n:ℝ) + 1 / 2) * θ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((((b - n : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; unfold band; push_cast; ring
    linear_combination ((1 / √2 : ℝ) : ℂ) * c b * hE
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hE : Complex.exp ((((-(band b * θ)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(((n:ℝ) + 1 / 2) * θ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((((-(b + n + 1) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; unfold band; push_cast; ring
    linear_combination ((1 / √2 : ℝ) : ℂ) * (starRingEnd ℂ) (c b) * hE

/-- **The twisted Fourier coefficients of a real loop function.** In the form of the pilot's goal
(`Patterns.Analysis.Targets.colour_fibre_function_space_goal`), the coefficient of `√2 Re Σ_{b∈S} c_b e^{im_bθ}`
at the band `n` is `(c_n + c̄_{−n−1})/√2`, each term present only when its band is in `S` (`I-col.md`, (2):
`ŵ_m = (a_m + ā_{−m})/√2`). -/
theorem loop_coeff (S : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    ((1 / (2 * π) : ℝ) : ℂ) * ∫ θ in (0:ℝ)..(2 * π),
        ((loopFn S c θ : ℝ) : ℂ) * Complex.exp (((-(((n:ℝ) + 1 / 2) * θ) : ℝ) : ℂ) * Complex.I) =
      ((1 / √2 : ℝ) : ℂ) * ((if n ∈ S then c n else 0) +
        (if reflectBand n ∈ S then (starRingEnd ℂ) (c (reflectBand n)) else 0)) := by
  simp_rw [coeff_integrand S c n]
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ => ∑ b ∈ S, ((1 / √2 : ℝ) : ℂ) * c b *
          Complex.exp (((((b - n : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ => ∑ b ∈ S, ((1 / √2 : ℝ) : ℂ) * (starRingEnd ℂ) (c b) *
          Complex.exp (((((-(b + n + 1) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun b _ => (by fun_prop : Continuous fun θ : ℝ =>
      ((1 / √2 : ℝ) : ℂ) * c b * Complex.exp (((((b - n : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun b _ => (by fun_prop : Continuous fun θ : ℝ =>
      ((1 / √2 : ℝ) : ℂ) * (starRingEnd ℂ) (c b) *
        Complex.exp (((((-(b + n + 1) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_int]
  have h1 : ∀ b : ℤ, (b - n = 0) ↔ (b = n) := fun b => sub_eq_zero
  have h2 : ∀ b : ℤ, (-(b + n + 1) = 0) ↔ (b = reflectBand n) := fun b => by unfold reflectBand; omega
  simp_rw [h1, h2]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
  have hπ : ((π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- **Parseval on the loop, through the pilot's closure.** For a real loop function in which no occupied line is
paired with its reflected line (in particular a wave of one direction), `∫ w² dμ = Σ_{b∈S} |c_b|²`. Obtained from
`Pilot.Closed.colour_fibre_function_space_goal_closed` (the twisted Parseval identity for `C¹` data; its target
statement was read by LEAN-3; the pilot's proof is kernel-checked and provisional, unread by an independent audit),
at zero displacement data and `ν = 0`, with the coefficients of `loop_coeff`. -/
theorem loop_parseval (S : Finset ℤ) (c : ℤ → ℂ)
    (hdir : ∀ b ∈ S, ∀ b' ∈ S, c b ≠ 0 → c b' ≠ 0 → b' ≠ reflectBand b) :
    1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), loopFn S c θ ^ 2 = ∑ b ∈ S, ‖c b‖ ^ 2 := by
  have hcont := loopFn_continuous S c
  -- The hypotheses of the pilot's closure, at types written here (the upstream numerals' auxiliary proofs stay
  -- upstream).
  have hd0 : ∀ θ : ℝ, HasDerivAt (fun _ : ℝ => (0:ℂ)) (0:ℂ) θ := fun θ => hasDerivAt_const θ 0
  have hc0 : Continuous fun _ : ℝ => (0:ℂ) := continuous_const
  have hc1 : Continuous fun θ : ℝ => ((loopFn S c θ : ℝ) : ℂ) := Complex.continuous_ofReal.comp hcont
  have ht0 : ∀ θ : ℝ, (0:ℂ) = -(0:ℂ) := fun _ => neg_zero.symm
  have ht1 : ∀ θ : ℝ, ((loopFn S c (θ + 2 * π) : ℝ) : ℂ) = -((loopFn S c θ : ℝ) : ℂ) := fun θ => by
    rw [loopFn_twist, Complex.ofReal_neg]
  -- The pilot's closure, at the type written here.
  have hP : HasSum (fun m : ℤ => π * 1 *
        (‖((1 / (2 * π) : ℝ) : ℂ) * ∫ θ in (0:ℝ)..(2 * π),
            ((loopFn S c θ : ℝ) : ℂ) * Complex.exp (((-(((m:ℝ) + 1 / 2) * θ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 +
         (0:ℝ) ^ 2 * ((m:ℝ) + 1 / 2) ^ 2 *
         ‖((1 / (2 * π) : ℝ) : ℂ) * ∫ θ in (0:ℝ)..(2 * π),
            (0:ℂ) * Complex.exp (((-(((m:ℝ) + 1 / 2) * θ) : ℝ) : ℂ) * Complex.I)‖ ^ 2))
      (1 / 2 * ∫ θ in (0:ℝ)..(2 * π), (‖((loopFn S c θ : ℝ) : ℂ)‖ ^ 2 + (0:ℝ) ^ 2 * ‖(0:ℂ)‖ ^ 2)) :=
    Pilot.Closed.colour_fibre_function_space_goal_closed 1 0 (fun _ => 0) (fun _ => 0)
      (fun θ => ((loopFn S c θ : ℝ) : ℂ)) hd0 hc0 hc1 ht0 ht1
  set X : ℤ → ℂ := fun m => if m ∈ S then c m else 0 with hX
  set Y : ℤ → ℂ := fun m => if reflectBand m ∈ S then (starRingEnd ℂ) (c (reflectBand m)) else 0 with hY
  have hsq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hXY : ∀ m : ℤ, ‖X m + Y m‖ ^ 2 = ‖X m‖ ^ 2 + ‖Y m‖ ^ 2 := by
    intro m
    by_cases hx : X m = 0
    · rw [hx, zero_add, norm_zero]; ring
    by_cases hy : Y m = 0
    · rw [hy, add_zero, norm_zero]; ring
    exfalso
    have hm : m ∈ S := by
      by_contra h; exact hx (by simp only [hX, ite_eq_right h])
    have hr : reflectBand m ∈ S := by
      by_contra h; exact hy (by simp only [hY, ite_eq_right h])
    have hcm : c m ≠ 0 := fun h => hx (by simp only [hX, ite_eq_left hm, h])
    have hc' : c (reflectBand m) ≠ 0 := fun h => hy (by simp only [hY, ite_eq_left hr, h, map_zero])
    exact hdir m hm (reflectBand m) hr hcm hc' rfl
  have hP' : HasSum (fun m : ℤ => π / 2 * ‖X m‖ ^ 2 + π / 2 * ‖Y m‖ ^ 2)
      (1 / 2 * ∫ θ in (0:ℝ)..(2 * π), loopFn S c θ ^ 2) := by
    convert hP using 1
    · funext m
      rw [loop_coeff S c m]
      simp only [zero_mul, intervalIntegral.integral_zero, mul_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hsq, hXY m]
      ring
    · congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
  have h1 : HasSum (fun m : ℤ => π / 2 * ‖X m‖ ^ 2) (∑ b ∈ S, π / 2 * ‖c b‖ ^ 2) := by
    have : HasSum (fun m : ℤ => π / 2 * ‖X m‖ ^ 2) (∑ b ∈ S, π / 2 * ‖X b‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero (fun m hm => by simp only [hX, ite_eq_right hm, norm_zero]; ring)
    convert this using 1
    exact Finset.sum_congr rfl fun b hb => by simp only [hX, ite_eq_left hb]
  have h2 : HasSum (fun m : ℤ => π / 2 * ‖Y m‖ ^ 2) (∑ b ∈ S, π / 2 * ‖c b‖ ^ 2) := by
    have : HasSum (fun m : ℤ => π / 2 * ‖Y m‖ ^ 2) (∑ b ∈ S.image reflectBand, π / 2 * ‖Y b‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero (fun m hm => by
        have : reflectBand m ∉ S := fun h => hm (Finset.mem_image.2 ⟨reflectBand m, h,
          reflectBand_reflectBand m⟩)
        simp only [hY, ite_eq_right this, norm_zero]; ring)
    convert this using 1
    rw [Finset.sum_image (fun x _ y _ h => reflectBand_injective h)]
    exact Finset.sum_congr rfl fun b hb => by
      simp only [hY, reflectBand_reflectBand, ite_eq_left hb, Complex.norm_conj]
  have hu := hP'.unique (h1.add h2)
  rw [← Finset.sum_add_distrib] at hu
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have e : ∑ b ∈ S, (π / 2 * ‖c b‖ ^ 2 + π / 2 * ‖c b‖ ^ 2) = π * ∑ b ∈ S, ‖c b‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [e] at hu
  field_simp
  linarith

/-- `p − νw_θ` is the real loop function of the positive-direction coefficients `plusC`. -/
theorem vel_sub_slope (ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ θ : ℝ) :
    vel ν S a τ θ - ν * slope ν S a τ θ = loopFn S (plusC ν τ a) θ := by
  have hc : (fun b => velC ν τ a b + ((-ν : ℝ) : ℂ) * slopeC ν τ a b) = plusC ν τ a := by
    funext b
    unfold velC slopeC plusC lineFreq
    split_ifs with h
    · rw [abs_of_pos ((band_pos_iff b).2 h)]; push_cast; ring
    · rw [abs_of_neg (band_neg_of_neg b (by omega))]; push_cast; ring
  rw [← hc, loopFn_add, loopFn_smul]
  unfold vel slope; ring

/-- `p + νw_θ` is the real loop function of the negative-direction coefficients `minusC`. -/
theorem vel_add_slope (ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ θ : ℝ) :
    vel ν S a τ θ + ν * slope ν S a τ θ = loopFn S (minusC ν τ a) θ := by
  have hc : (fun b => velC ν τ a b + ((ν : ℝ) : ℂ) * slopeC ν τ a b) = minusC ν τ a := by
    funext b
    unfold velC slopeC minusC lineFreq
    split_ifs with h
    · rw [abs_of_pos ((band_pos_iff b).2 h)]; push_cast; ring
    · rw [abs_of_neg (band_neg_of_neg b (by omega))]; push_cast; ring
  rw [← hc, loopFn_add, loopFn_smul]
  unfold vel slope; ring

/-- The squared modulus of a directed coefficient of `p ∓ νw_θ`, `4ω_m²|a_m|²` on its direction. -/
theorem norm_dirC (ν τ : ℝ) (a : ℤ → ℂ) (b : ℤ) :
    ‖-(2 * Complex.I * (lineFreq ν b : ℂ)) * evolve ν τ a b‖ ^ 2 = 4 * (lineFreq ν b) ^ 2 * ‖a b‖ ^ 2 := by
  rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    norm_evolve, mul_pow, mul_pow, mul_pow, sq_abs]
  norm_num

/-- **The positive-direction energy by quadrature**, `E₊ = (M/4)∫(p − νw_θ)² dμ = Σ_{m>0} E_m`, at every clock
reading. -/
theorem loopPlus_eq (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ : ℝ) :
    loopPlus M ν S a τ = ∑ b ∈ S.filter (fun b => 0 ≤ b), lineE M ν b (a b) := by
  unfold loopPlus
  simp_rw [vel_sub_slope ν S a τ]
  rw [loop_parseval S (plusC ν τ a) (fun b _ b' _ hb hb' => by
    have h1 : 0 ≤ b := by
      by_contra h; exact hb (by unfold plusC; rw [ite_eq_right h])
    have h2 : 0 ≤ b' := by
      by_contra h; exact hb' (by unfold plusC; rw [ite_eq_right h])
    unfold reflectBand; omega)]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold plusC
  split_ifs with h
  · rw [norm_dirC]; unfold lineE lineFreq; rw [mul_pow, sq_abs]; ring
  · simp

/-- **The negative-direction energy by quadrature**, `E₋ = (M/4)∫(p + νw_θ)² dμ = Σ_{m<0} E_m`, at every clock
reading. -/
theorem loopMinus_eq (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ : ℝ) :
    loopMinus M ν S a τ = ∑ b ∈ S.filter (fun b => ¬ 0 ≤ b), lineE M ν b (a b) := by
  unfold loopMinus
  simp_rw [vel_add_slope ν S a τ]
  rw [loop_parseval S (minusC ν τ a) (fun b _ b' _ hb hb' => by
    have h1 : b < 0 := by
      by_contra h; exact hb (by unfold minusC; rw [ite_eq_left (by omega)])
    have h2 : b' < 0 := by
      by_contra h; exact hb' (by unfold minusC; rw [ite_eq_left (by omega)])
    unfold reflectBand; omega)]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold minusC
  split_ifs with h
  · simp
  · rw [norm_dirC]; unfold lineE lineFreq; rw [mul_pow, sq_abs]; ring

/-- **The readings by quadrature on the loop.** For every finite set of lines, every `M`, every `ν > 0` and every
clock reading `τ`, the integrals that define the readings of the free wave on the loop equal the modal formulas
of the Form: `E_C = ∫(M/2)(p² + ν²w_θ²)dμ = Σ_m E_m`, `J_C = ∫ −Mp w_θ dμ = Σ_m J_m`, `E₊ = Σ_{m>0} E_m`,
`E₋ = Σ_{m<0} E_m` (`I-col.md`, (3) and (4); `III-up.md` section III-01: "`E_m, J_m, E_C, J_C` by the modal
formulas and by quadrature"). Each is independent of `τ`: the readings persist. DERIVED on the colour Form,
through the provisional `Pilot.Closed.colour_fibre_function_space_goal_closed` (`loop_parseval`). -/
theorem loop_readings (M ν : ℝ) (hν : 0 < ν) (S : Finset ℤ) (a : ℤ → ℂ) (τ : ℝ) :
    loopEnergy M ν S a τ = waveE M ν S a ∧ loopReading M ν S a τ = waveJ M ν S a ∧
      loopPlus M ν S a τ = ∑ b ∈ S.filter (fun b => 0 ≤ b), lineE M ν b (a b) ∧
      loopMinus M ν S a τ = ∑ b ∈ S.filter (fun b => ¬ 0 ≤ b), lineE M ν b (a b) := by
  have hp := loopPlus_eq M ν S a τ
  have hm := loopMinus_eq M ν S a τ
  have hcv : Continuous fun θ => vel ν S a τ θ := loopFn_continuous S (velC ν τ a)
  have hcs : Continuous fun θ => slope ν S a τ θ := loopFn_continuous S (slopeC ν τ a)
  have hi1 : IntervalIntegrable (fun θ => (vel ν S a τ θ - ν * slope ν S a τ θ) ^ 2) MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => (vel ν S a τ θ - ν * slope ν S a τ θ) ^ 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => (vel ν S a τ θ + ν * slope ν S a τ θ) ^ 2) MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => (vel ν S a τ θ + ν * slope ν S a τ θ) ^ 2).intervalIntegrable _ _
  have hsum : (∫ θ in (0:ℝ)..(2 * π), (vel ν S a τ θ - ν * slope ν S a τ θ) ^ 2) +
      (∫ θ in (0:ℝ)..(2 * π), (vel ν S a τ θ + ν * slope ν S a τ θ) ^ 2) =
      2 * ∫ θ in (0:ℝ)..(2 * π), (vel ν S a τ θ ^ 2 + ν ^ 2 * slope ν S a τ θ ^ 2) := by
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
    congr 1; funext θ; ring
  have hdiff : M / 4 * ((∫ θ in (0:ℝ)..(2 * π), (vel ν S a τ θ - ν * slope ν S a τ θ) ^ 2) -
      (∫ θ in (0:ℝ)..(2 * π), (vel ν S a τ θ + ν * slope ν S a τ θ) ^ 2)) =
      ν * ∫ θ in (0:ℝ)..(2 * π), -(M * vel ν S a τ θ * slope ν S a τ θ) := by
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1; funext θ; ring
  have hE : loopEnergy M ν S a τ = loopPlus M ν S a τ + loopMinus M ν S a τ := by
    unfold loopEnergy loopPlus loopMinus
    linear_combination (-(M / 4) * (1 / (2 * π))) * hsum
  have hJ : ν * loopReading M ν S a τ = loopPlus M ν S a τ - loopMinus M ν S a τ := by
    unfold loopReading loopPlus loopMinus
    linear_combination (-(1 / (2 * π))) * hdiff
  obtain ⟨sE, sJ⟩ := directional_split M ν S a
  refine ⟨by rw [hE, hp, hm, sE], ?_, hp, hm⟩
  apply mul_left_cancel₀ hν.ne'
  rw [hJ, hp, hm, sJ]

/-! ### The marked reflection and the worked waves -/

/-- **The marked reflection** `a_m ↦ a_{−m}` on a finite set of lines reverses the signed reading, preserves the
energy and squares to the identity, on the coefficients and on the set of bands. -/
theorem reflection (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) :
    waveJ M ν (S.image reflectBand) (reflectCoeff a) = -waveJ M ν S a ∧
      waveE M ν (S.image reflectBand) (reflectCoeff a) = waveE M ν S a ∧
      reflectCoeff (reflectCoeff a) = a ∧ (S.image reflectBand).image reflectBand = S := by
  have hinj : Set.InjOn reflectBand (S : Set ℤ) := fun x _ y _ h => reflectBand_injective h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold waveJ
    rw [Finset.sum_image hinj, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by
      simp only [reflectCoeff, reflectBand_reflectBand]; exact lineJ_reflect M ν b (a b)
  · unfold waveE
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun b _ => by
      simp only [reflectCoeff, reflectBand_reflectBand]; exact lineE_reflect M ν b (a b)
  · funext b; simp only [reflectCoeff, reflectBand_reflectBand]
  · rw [Finset.image_image]
    have : reflectBand ∘ reflectBand = id := funext reflectBand_reflectBand
    rw [this, Finset.image_id]

/-- The totals of the three-line wave in the declared units: `E_C = 1/2`, `J_C = 1/4`, `J_* = 1/4`. -/
theorem three_line_totals :
    waveE 1 2 {0, 1, 2} threeLine = 1/2 ∧ waveJ 1 2 {0, 1, 2} threeLine = 1/4 ∧ trialUnit 1 2 = 1/4 := by
  obtain ⟨hE0, hJ0, hE1, hJ1, hE2, hJ2⟩ := three_line_values
  refine ⟨?_, ?_, by unfold trialUnit; norm_num⟩
  · unfold waveE
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hE0, hE1, hE2]
    norm_num
  · unfold waveJ
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hJ0, hJ1, hJ2]
    norm_num

/-- **The three-line wave on the loop, by quadrature, at every clock reading.** In the declared units the free
wave of the three lines has `E_C = ∫(M/2)(p² + ν²w_θ²)dμ = 1/2`, `J_C = ∫ −Mp w_θ dμ = 1/4`, all in the positive
direction (`E₊ = 1/2`, `E₋ = 0`); its marked reflection has `E_C = 1/2` and `J_C = −1/4`, trial count `−1`
(`III-up.md` section III-18, block 7: "three-line E_C", "three-line J_C", "reflected E_C", "reflected J_C" by
quadrature at `τ = 0.31`; here at every `τ`). DERIVED on the colour Form, through the provisional
`Pilot.Closed.colour_fibre_function_space_goal_closed`. -/
theorem three_line_on_loop (τ : ℝ) :
    loopEnergy 1 2 {0, 1, 2} threeLine τ = 1/2 ∧ loopReading 1 2 {0, 1, 2} threeLine τ = 1/4 ∧
      loopPlus 1 2 {0, 1, 2} threeLine τ = 1/2 ∧ loopMinus 1 2 {0, 1, 2} threeLine τ = 0 ∧
      loopEnergy 1 2 (({0, 1, 2} : Finset ℤ).image reflectBand) (reflectCoeff threeLine) τ = 1/2 ∧
      loopReading 1 2 (({0, 1, 2} : Finset ℤ).image reflectBand) (reflectCoeff threeLine) τ = -(1/4) ∧
      loopReading 1 2 (({0, 1, 2} : Finset ℤ).image reflectBand) (reflectCoeff threeLine) τ /
        trialUnit 1 2 = -1 := by
  obtain ⟨hE, hJ, hT⟩ := three_line_totals
  obtain ⟨lE, lJ, lP, lM⟩ := loop_readings 1 2 (by norm_num) {0, 1, 2} threeLine τ
  obtain ⟨rE, rJ, rP, rM⟩ := loop_readings 1 2 (by norm_num) (({0, 1, 2} : Finset ℤ).image reflectBand)
    (reflectCoeff threeLine) τ
  obtain ⟨fJ, fE, -, -⟩ := reflection 1 2 {0, 1, 2} threeLine
  have hfilt : ({0, 1, 2} : Finset ℤ).filter (fun b => 0 ≤ b) = {0, 1, 2} := by decide
  have hfilt' : ({0, 1, 2} : Finset ℤ).filter (fun b => ¬ 0 ≤ b) = ∅ := by decide
  refine ⟨by rw [lE, hE], by rw [lJ, hJ], ?_, ?_, by rw [rE, fE, hE], by rw [rJ, fJ, hJ],
    by rw [rJ, fJ, hJ, hT]; norm_num⟩
  · rw [lP, hfilt, ← hE]; rfl
  · rw [lM, hfilt', Finset.sum_empty]

/-- **The occupied directional zero on the loop, by quadrature, at every clock reading.** The positive line in
band `0` and its reflected line in band `−1` with equal coefficients have `J_C = 0` at `E_C = 1/3`, with
`E₊ = E₋ = 1/6`: the signed reading cancels and the energy of both lines stays (`III-up.md` section III-29,
"Cancellation"; the program, block 7, "meson pairing" by quadrature at `τ = 0`; here at every `τ`). The pair is
mapped to itself by the marked reflection (`self_conjugate_pair`) and its wave is symmetric about the mark
(`neutral_pair_symmetric`). DERIVED on the colour Form, through the provisional
`Pilot.Closed.colour_fibre_function_space_goal_closed`. -/
theorem neutral_pair_on_loop (τ : ℝ) :
    loopReading 1 2 {0, -1} neutralPair τ = 0 ∧ loopEnergy 1 2 {0, -1} neutralPair τ = 1/3 ∧
      loopPlus 1 2 {0, -1} neutralPair τ = 1/6 ∧ loopMinus 1 2 {0, -1} neutralPair τ = 1/6 ∧
      reflectCoeff neutralPair = neutralPair := by
  obtain ⟨hE0, hJ0, hE1, hJ1⟩ := neutral_pair_values
  obtain ⟨lE, lJ, lP, lM⟩ := loop_readings 1 2 (by norm_num) {0, -1} neutralPair τ
  have hfilt : ({0, -1} : Finset ℤ).filter (fun b => 0 ≤ b) = {0} := by decide
  have hfilt' : ({0, -1} : Finset ℤ).filter (fun b => ¬ 0 ≤ b) = {-1} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lJ]; unfold waveJ; rw [Finset.sum_pair (by decide), hJ0, hJ1]; norm_num
  · rw [lE]; unfold waveE; rw [Finset.sum_pair (by decide), hE0, hE1]; norm_num
  · rw [lP, hfilt, Finset.sum_singleton, hE0]
  · rw [lM, hfilt', Finset.sum_singleton, hE1]
  · refine (self_conjugate_pair neutralPair (fun b h0 h1 => ?_)).2 ?_
    · unfold neutralPair; rw [ite_eq_right (by omega)]
    · unfold neutralPair; rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]

/-- **The candidate test on the worked waves.** On III-14's candidate (the comparison of `J_C` in the trial unit
`J_*`), the return multiplier `e^{2πiJ_C/J_*}` is `e^{2πi/3} ≠ 1` for a lone line of the three-line wave (trial
count `1/3`), `≠ 1` for its reflected line (`−1/3`), and `1` for the three lines (`1`), for their reflection (`−1`)
and for the band-neutral pair (`0`). An implication of a closing that is not supplied; nothing rests on it. -/
theorem candidate_waves :
    waveJ 1 2 {0} threeLine / trialUnit 1 2 = 1/3 ∧
      Complex.exp (2 * π * Complex.I * ((waveJ 1 2 {0} threeLine / trialUnit 1 2 : ℝ) : ℂ)) ≠ 1 ∧
      Complex.exp (2 * π * Complex.I * ((waveJ 1 2 (({0} : Finset ℤ).image reflectBand)
        (reflectCoeff threeLine) / trialUnit 1 2 : ℝ) : ℂ)) ≠ 1 ∧
      Complex.exp (2 * π * Complex.I * ((waveJ 1 2 {0, 1, 2} threeLine / trialUnit 1 2 : ℝ) : ℂ)) = 1 ∧
      Complex.exp (2 * π * Complex.I * ((waveJ 1 2 (({0, 1, 2} : Finset ℤ).image reflectBand)
        (reflectCoeff threeLine) / trialUnit 1 2 : ℝ) : ℂ)) = 1 ∧
      Complex.exp (2 * π * Complex.I * ((waveJ 1 2 {0, -1} neutralPair / trialUnit 1 2 : ℝ) : ℂ)) = 1 := by
  obtain ⟨_, hJ0, -, -, -, -⟩ := three_line_values
  obtain ⟨-, hJ, hT⟩ := three_line_totals
  obtain ⟨-, nJ0, -, nJ1⟩ := neutral_pair_values
  obtain ⟨-, m13, m13', m1, m1', m0⟩ := candidate_test
  have h1 : waveJ 1 2 {0} threeLine / trialUnit 1 2 = 1/3 := by
    unfold waveJ; rw [Finset.sum_singleton, hJ0, hT]; norm_num
  have h1' : waveJ 1 2 (({0} : Finset ℤ).image reflectBand) (reflectCoeff threeLine) / trialUnit 1 2 =
      -(1/3) := by
    rw [(reflection 1 2 {0} threeLine).1, neg_div]
    unfold waveJ; rw [Finset.sum_singleton, hJ0, hT]; norm_num
  have h3 : waveJ 1 2 {0, 1, 2} threeLine / trialUnit 1 2 = 1 := by rw [hJ, hT]; norm_num
  have h3' : waveJ 1 2 (({0, 1, 2} : Finset ℤ).image reflectBand) (reflectCoeff threeLine) / trialUnit 1 2 =
      -1 := by
    rw [(reflection 1 2 {0, 1, 2} threeLine).1, hJ, hT]; norm_num
  have hz : waveJ 1 2 {0, -1} neutralPair / trialUnit 1 2 = 0 := by
    unfold waveJ; rw [Finset.sum_pair (by decide), nJ0, nJ1]; norm_num
  exact ⟨h1, by rw [h1]; exact m13, by rw [h1']; exact m13', by rw [h3]; exact m1, by rw [h3']; exact m1',
    by rw [hz]; exact m0⟩

/-! ### The full finite-energy domain, any band, complete cancellation, the line count and amplitude scaling -/

/-- **The finite lines are the certified coefficient carrier.** For a finite-energy coefficient family of the
certified `Patterns.Analysis.Colour.FEModes` whose coefficients vanish off `S`, its energy and reading are `waveE`
and `waveJ` of the lines in `S` (`om ν k = ν|k + 1/2|`, `mh k = k + 1/2`; `I-col.md`, (4)). -/
theorem fe_finite (M ν : ℝ) (S : Finset ℤ) (x : Patterns.Analysis.Colour.FEModes ν M)
    (hx : ∀ k ∉ S, x.a k = 0) :
    Patterns.Analysis.Colour.energy x = waveE M ν S x.a ∧
      Patterns.Analysis.Colour.reading x = waveJ M ν S x.a := by
  constructor
  · unfold Patterns.Analysis.Colour.energy waveE
    rw [tsum_eq_sum (s := S) (fun k hk => by rw [hx k hk]; simp)]
    exact Finset.sum_congr rfl fun k _ => by
      unfold lineE band Patterns.Analysis.Colour.om; rw [mul_pow, sq_abs, mul_pow]
  · unfold Patterns.Analysis.Colour.reading waveJ
    rw [tsum_eq_sum (s := S) (fun k hk => by rw [hx k hk]; simp)]
    exact Finset.sum_congr rfl fun k _ => by
      unfold lineJ band Patterns.Analysis.Colour.om Patterns.Analysis.Colour.mh; ring

/-- **The directional bound on the full finite-energy domain.** For `M, ν ≥ 0` and every finite-energy
coefficient family (infinitely many occupied bands allowed), `ν|J_C| ≤ E_C` (`I-col.md`, (4): "Finite energy
means `Σ_m E_m < ∞`"; "`E_C ≥ ν|J_C|`"). From the certified `Patterns.Analysis.Colour.directional_sums`
(`E = E₊ + E₋`, `νJ = E₊ − E₋`). The frozen `directional_bound_goal` states it on finite sets of lines. -/
theorem directional_bound_fe (M ν : ℝ) (hM : 0 ≤ M) (hν : 0 ≤ ν)
    (x : Patterns.Analysis.Colour.FEModes ν M) :
    ν * |Patterns.Analysis.Colour.reading x| ≤ Patterns.Analysis.Colour.energy x := by
  obtain ⟨h1, h2⟩ := Patterns.Analysis.Colour.directional_sums hM x
  have hp : 0 ≤ Patterns.Analysis.Colour.energyPlus x := tsum_nonneg fun k => by
    split_ifs
    · exact Patterns.Analysis.Colour.term_nonneg hM k _
    · exact le_rfl
  have hm : 0 ≤ Patterns.Analysis.Colour.energyMinus x := tsum_nonneg fun k => by
    split_ifs
    · exact le_rfl
    · exact Patterns.Analysis.Colour.term_nonneg hM k _
  have e : ν * |Patterns.Analysis.Colour.reading x| = |ν * Patterns.Analysis.Colour.reading x| := by
    rw [abs_mul, abs_of_nonneg hν]
  rw [e, h2, h1]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp, abs_of_nonneg hm])

/-- **The occupied directional zero in every band.** For every `M, ν`, every band `b` and every coefficient `z`, a
line in band `b` and its reflected line in band `−b − 1` with the same coefficient give `J_C = 0` and `E_C` equal
to the sum of the two line energies, `2E_m` (`III-up.md` section III-29, "Cancellation": "a positive line and its
reflected line in one band give `J_C = 0` and `E_C` equal to the sum of the two line energies"). The frozen
`occupied_zero_goal` is its instance at band `0` in the declared units. -/
theorem occupied_zero_band (M ν : ℝ) (b : ℤ) (z : ℂ) :
    waveJ M ν {b, reflectBand b} (fun k => if k = b ∨ k = reflectBand b then z else 0) = 0 ∧
      waveE M ν {b, reflectBand b} (fun k => if k = b ∨ k = reflectBand b then z else 0) =
        2 * lineE M ν b z := by
  have hne : b ≠ reflectBand b := by unfold reflectBand; omega
  have h1 : (if b = b ∨ b = reflectBand b then z else 0) = z := ite_eq_left (Or.inl rfl)
  have h2 : (if reflectBand b = b ∨ reflectBand b = reflectBand b then z else 0) = z :=
    ite_eq_left (Or.inr rfl)
  constructor
  · unfold waveJ; rw [Finset.sum_pair hne]; beta_reduce; rw [h1, h2, lineJ_reflect]; ring
  · unfold waveE; rw [Finset.sum_pair hne]; beta_reduce; rw [h1, h2, lineE_reflect]; ring

/-- **Complete cancellation leaves no energy.** For every `M, ν`, finite set of lines and coefficients `a, c`, the
energy of the superposition is `E[a + c] = E[a] + E[c] + 2Σ_m M(νm)² Re(a_m c̄_m)`; for the complete negative
`c = −a` the cross term is minus the energy, so `E[a + (−a)] = 0`, `J_C = 0` and the wave itself vanishes at every
clock reading and every point of the loop, while `E[a] + E[−a] = 2E[a]` (`III-up.md` section III-12,
"Cancellation and energy": "For the complete negative of a wave, the cross term equals minus the energy, so
`E[u + (−u)] = 0`, `E[u] + E[−u] = 2E[u] > 0`. Exact cancellation of both data leaves no local wave energy, on the
colour loop and on the charge interval"; section III-29: "`u + (−u)` in one mode is the vacuum, `E = 0`"). The
author's hint (HINT, 16 November 2026, `msg_113`, OPL-0109; no ruling ID was supplied): "There is a decent chance
that it dissapears due to destructive interference. This is actually a pretty good clue. If it looks like things
cancel each other out, then I don't think they can have a mass equivalent. This is from conservation mass energy
laws." It holds exactly for wave cancellation: what cancels completely has no local energy. The occupied zero
(`occupied_zero_band`) is the cancellation of a signed reading only, which leaves the energy in place. DERIVED on
the colour Form. -/
theorem complete_cancellation (M ν : ℝ) (S : Finset ℤ) (a c : ℤ → ℂ) :
    waveE M ν S (fun b => a b + c b) = waveE M ν S a + waveE M ν S c +
        2 * ∑ b ∈ S, M * (ν * band b) ^ 2 * (a b * (starRingEnd ℂ) (c b)).re ∧
      waveE M ν S (fun b => a b + -a b) = 0 ∧ waveJ M ν S (fun b => a b + -a b) = 0 ∧
      (∀ τ θ : ℝ, wave ν S (fun b => a b + -a b) τ θ = 0) ∧
      waveE M ν S a + waveE M ν S (fun b => -a b) = 2 * waveE M ν S a := by
  have hz : (fun b => a b + -a b) = fun _ => (0:ℂ) := funext fun b => add_neg_cancel (a b)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold waveE lineE
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]; ring
  · rw [hz]; unfold waveE lineE; simp
  · rw [hz]; unfold waveJ lineJ; simp
  · intro τ θ; rw [hz]; unfold wave loopFn dsum evolve; simp
  · unfold waveE lineE
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [norm_neg]; ring

/-- **The number of lines is a preparation datum.** For every `k ≥ 1`, `k` positive lines in the bands
`0, …, k − 1` with `a_m = 1/(√(8k) m)` have, in the declared units `M = 1`, `ν = 2`, `E_m = 1/(2k)`,
`J_m = 1/(4k)` and trial count `1/k` on each line, and in all the three-line wave's whole reading `E_C = 1/2`,
`J_C = 1/4 = J_*`, trial count `1` (`k = 3` has the moduli of `threeLine`; `k = 1` is one line in band `0`).
Manuscript section 2.2, "The match": "Three resolved harmonics can occur in one wave, and their number can be
changed while the whole reading stays the same. These are consequences of the Form". The certified rational
arithmetic is `Patterns.Finite.Algebra.k_harmonics` (C.SPLIT.k) and `three_harmonics` (C.SPLIT.three). So the
number of lines and the count `1/3` per line are preparation data of the whole, read on CC-P05's unit, as
`III-up.md` section III-09 says of the electric `2/3`: no colour equation selects them. DERIVED on the colour
Form. -/
theorem k_line_wave (k : ℕ) (hk : 0 < k) :
    (∀ b ∈ kLines k, lineE 1 2 b (kLine k b) = 1 / (2 * k) ∧ lineJ 1 2 b (kLine k b) = 1 / (4 * k) ∧
        lineJ 1 2 b (kLine k b) / trialUnit 1 2 = 1 / k) ∧
      waveE 1 2 (kLines k) (kLine k) = 1 / 2 ∧ waveJ 1 2 (kLines k) (kLine k) = 1 / 4 ∧
      waveJ 1 2 (kLines k) (kLine k) / trialUnit 1 2 = 1 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hT : trialUnit 1 2 = 1 / 4 := by unfold trialUnit; norm_num
  have hline : ∀ b ∈ kLines k, lineE 1 2 b (kLine k b) = 1 / (2 * k) ∧
      lineJ 1 2 b (kLine k b) = 1 / (4 * k) := by
    intro b hb
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hb
    have hm : 0 < band (n : ℤ) := (band_pos_iff _).2 (by positivity)
    have h8 : (0:ℝ) ≤ 8 * k := by positivity
    have hn : ‖kLine k (n : ℤ)‖ ^ 2 = 1 / (8 * k * band (n : ℤ) ^ 2) := by
      unfold kLine
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt h8]
      ring
    unfold lineE lineJ
    rw [hn, abs_of_pos hm]
    constructor <;> field_simp <;> ring
  have hcard : (kLines k).card = k := by
    unfold kLines
    rw [Finset.card_image_of_injective _ (fun x y h => by exact_mod_cast h), Finset.card_range]
  have hE : waveE 1 2 (kLines k) (kLine k) = 1 / 2 := by
    unfold waveE
    rw [Finset.sum_congr rfl fun b hb => (hline b hb).1, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp
  have hJ : waveJ 1 2 (kLines k) (kLine k) = 1 / 4 := by
    unfold waveJ
    rw [Finset.sum_congr rfl fun b hb => (hline b hb).2, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp
  refine ⟨fun b hb => ⟨(hline b hb).1, (hline b hb).2, ?_⟩, hE, hJ, by rw [hJ, hT]; norm_num⟩
  rw [(hline b hb).2, hT]; field_simp

/-- The three-line wave has the moduli of the `k = 3` wave of `k_line_wave`: `|a_m|² = 1/(24 m²)` on both. -/
theorem three_line_moduli :
    ∀ b ∈ ({0, 1, 2} : Finset ℤ), ‖threeLine b‖ ^ 2 = ‖kLine 3 b‖ ^ 2 := by
  have hk : ∀ b : ℤ, ‖kLine 3 b‖ ^ 2 = 1 / (24 * band b ^ 2) := by
    intro b
    unfold kLine
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  intro b hb
  rw [hk]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · have : threeLine 0 = Complex.exp (((0:ℝ) : ℂ) * Complex.I) * ((1 / (√24 * (1/2)) : ℝ) : ℂ) := by
      unfold threeLine; rw [ite_eq_left rfl]; simp
    rw [this, norm_sq_line]; unfold band; norm_num
  · have : threeLine 1 = Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) * ((1 / (√24 * (3/2)) : ℝ) : ℂ) := by
      unfold threeLine; rw [ite_eq_right (by decide), ite_eq_left rfl]
    rw [this, norm_sq_line]; unfold band; norm_num
  · have : threeLine 2 = Complex.exp (((π : ℝ) : ℂ) * Complex.I) * ((1 / (√24 * (5/2)) : ℝ) : ℂ) := by
      unfold threeLine; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    rw [this, norm_sq_line]; unfold band; norm_num

/-- **Amplitude scaling.** Multiplying every directed coefficient by a real `r` multiplies `E_C`, `J_C` and the
positive action `𝓘_C` by `r²` and the wave by `r`, so the scaled wave keeps the sign return and solves the same
free equation (`I-col.md`, I-col-N: "Scaling any occupied state by `0 < λ < 1` scales `E_C, 𝓘_C, J_C` by `λ²`,
preserving the seam and free equation"). The certified coefficient form is
`Patterns.Analysis.Colour.no_least_action`. DERIVED on the colour Form. -/
theorem amplitude_scaling (M ν r : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) :
    waveE M ν S (fun b => (r : ℂ) * a b) = r ^ 2 * waveE M ν S a ∧
      waveJ M ν S (fun b => (r : ℂ) * a b) = r ^ 2 * waveJ M ν S a ∧
      waveAction M ν S (fun b => (r : ℂ) * a b) = r ^ 2 * waveAction M ν S a ∧
      ∀ τ θ : ℝ, wave ν S (fun b => (r : ℂ) * a b) τ θ = r * wave ν S a τ θ := by
  have hn : ∀ z : ℂ, ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨?_, ?_, ?_, fun τ θ => ?_⟩
  · unfold waveE lineE; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hn]; ring
  · unfold waveJ lineJ; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hn]; ring
  · unfold waveAction; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hn]; ring
  · have he : evolve ν τ (fun b => (r : ℂ) * a b) = fun b => (r : ℂ) * evolve ν τ a b := by
      funext b; unfold evolve; ring
    unfold wave; rw [he, loopFn_smul]

/-- **No least positive action, on the step's waves.** For every finite set of lines with positive action `𝓘_C`
and every proposed unit `s > 0`, the scaled wave of action `s/2` is a solved wave of the same Form (same bands,
same sign return, same free equation), with its reading scaled in the same ratio; and halving the squared
amplitudes halves every trial count. So no mode index or amplitude of the free Form decides a complete colour
packet (`I-col.md`, I-col-N: "Hence the full wave domain has **no least positive action or energy**"; "An
amplitude giving half of any proposed positive action unit passes the wave equation. Its physical admission cannot
be decided by its mode index"). This is the mathematics behind the stop `Leaf.complete_packet_closing`. -/
theorem no_least_action_lines (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (hI : 0 < waveAction M ν S a)
    (s : ℝ) (hs : 0 < s) :
    (∃ r : ℝ, 0 < r ∧ waveAction M ν S (fun b => (r : ℂ) * a b) = s / 2 ∧
        waveJ M ν S (fun b => (r : ℂ) * a b) = s / 2 / waveAction M ν S a * waveJ M ν S a) ∧
      waveJ M ν S (fun b => ((1 / √2 : ℝ) : ℂ) * a b) / trialUnit M ν = waveJ M ν S a / trialUnit M ν / 2 := by
  constructor
  · have hq : 0 ≤ s / 2 / waveAction M ν S a := by positivity
    refine ⟨√(s / 2 / waveAction M ν S a), Real.sqrt_pos.2 (by positivity), ?_, ?_⟩
    · rw [(amplitude_scaling M ν _ S a).2.2.1, Real.sq_sqrt hq]; field_simp
    · rw [(amplitude_scaling M ν _ S a).2.1, Real.sq_sqrt hq]
  · rw [(amplitude_scaling M ν _ S a).2.1, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring

/-- **The form of a closing.** For a unit `s_C > 0`, a compared reading `x` returns, `e^{2πix/s_C} = 1`, exactly
when `x/s_C ∈ ℤ`. By name from the certified `Patterns.Analysis.Colour.chart_return_iff` (I-col (9): "A physical
comparison with transition phase `exp(iIφ/s_C)` on this overlap would be single-valued exactly when
`I/s_C ∈ ℤ`"). Mathematics only: which reading, which domain and which `s_C` is the stop. -/
theorem closing_form (x sC : ℝ) (hs : 0 < sC) :
    Complex.exp (2 * π * Complex.I * ((x / sC : ℝ) : ℂ)) = 1 ↔ ∃ n : ℤ, x = n * sC := by
  rw [show 2 * π * Complex.I * ((x / sC : ℝ) : ℂ) = (((2 * π * x / sC) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Patterns.Analysis.Colour.chart_return_iff x sC hs

/-! ### The marked reflection on the wave itself -/

/-- The real loop function of reflected coefficients is the loop function read at `−θ`. -/
theorem loopFn_reflect (S : Finset ℤ) (c c' : ℤ → ℂ) (h : ∀ b, c' (reflectBand b) = c b) (θ : ℝ) :
    loopFn (S.image reflectBand) c' θ = loopFn S c (-θ) := by
  unfold loopFn dsum
  rw [Finset.sum_image (fun x _ y _ hxy => reflectBand_injective hxy)]
  have e : ∀ b ∈ S, c' (reflectBand b) * Complex.exp (((band (reflectBand b) * θ : ℝ) : ℂ) * Complex.I) =
      c b * Complex.exp (((band b * -θ : ℝ) : ℂ) * Complex.I) := fun b _ => by
    rw [h b, band_reflect, show -band b * θ = band b * -θ by ring]
  rw [Finset.sum_congr rfl e]

/-- **The marked reflection is the reflection of the loop about the mark.** The wave of the reflected lines is
the wave read at `−θ`, `𝒫_C w(τ, θ) = w(τ, −θ)`, with the velocity `p(τ, −θ)` and the slope `−w_θ(τ, −θ)`; it
interchanges the two directions, `E₊ ↔ E₋` (CC-P04's reversal `𝒫_C w(θ) = w(−θ)`, `III-antimatter.md` III-AM
(16), stated on the coefficients by `reflectCoeff`). DERIVED on the colour Form. -/
theorem wave_reflect (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (τ θ : ℝ) :
    wave ν (S.image reflectBand) (reflectCoeff a) τ θ = wave ν S a τ (-θ) ∧
      vel ν (S.image reflectBand) (reflectCoeff a) τ θ = vel ν S a τ (-θ) ∧
      slope ν (S.image reflectBand) (reflectCoeff a) τ θ = -slope ν S a τ (-θ) ∧
      loopPlus M ν (S.image reflectBand) (reflectCoeff a) τ = loopMinus M ν S a τ ∧
      loopMinus M ν (S.image reflectBand) (reflectCoeff a) τ = loopPlus M ν S a τ := by
  have hev : ∀ b, evolve ν τ (reflectCoeff a) (reflectBand b) = evolve ν τ a b := fun b => by
    unfold evolve reflectCoeff lineFreq; rw [reflectBand_reflectBand, band_reflect, abs_neg]
  have hinj : Set.InjOn reflectBand (S : Set ℤ) := fun x _ y _ h => reflectBand_injective h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact loopFn_reflect S _ _ hev θ
  · refine loopFn_reflect S _ _ (fun b => ?_) θ
    unfold velC; rw [hev]; unfold lineFreq; rw [band_reflect, abs_neg]
  · have h := loopFn_reflect S (fun b => ((-1 : ℝ) : ℂ) * slopeC ν τ a b) (slopeC ν τ (reflectCoeff a))
      (fun b => by unfold slopeC; rw [hev, band_reflect]; push_cast; ring) θ
    unfold slope; rw [h, loopFn_smul]; ring
  · rw [loopPlus_eq, loopMinus_eq, Finset.filter_image, Finset.sum_image (fun x _ y _ h => reflectBand_injective h)]
    refine Finset.sum_congr (Finset.filter_congr fun b _ => by unfold reflectBand; omega) fun b _ => ?_
    simp only [reflectCoeff, reflectBand_reflectBand]; exact lineE_reflect M ν b (a b)
  · rw [loopPlus_eq, loopMinus_eq, Finset.filter_image, Finset.sum_image (fun x _ y _ h => reflectBand_injective h)]
    refine Finset.sum_congr (Finset.filter_congr fun b _ => by unfold reflectBand; omega) fun b _ => ?_
    simp only [reflectCoeff, reflectBand_reflectBand]; exact lineE_reflect M ν b (a b)

/-- **The band-neutral pair with equal coefficients is symmetric about the mark**, `w(τ, −θ) = w(τ, θ)` at every
clock reading (`III-up.md` section III-29: "the band-neutral pair is mapped to itself by the marked reflection when
its two lines have equal coefficients, `a_m = a_{−m}`, so that the standing wave is symmetric about the mark"). -/
theorem neutral_pair_symmetric (ν τ θ : ℝ) :
    wave ν {0, -1} neutralPair τ (-θ) = wave ν {0, -1} neutralPair τ θ := by
  have himg : ({0, -1} : Finset ℤ).image reflectBand = {0, -1} := by decide
  have hfix : reflectCoeff neutralPair = neutralPair := (neutral_pair_on_loop 0).2.2.2.2
  have h := (wave_reflect 1 ν {0, -1} neutralPair τ θ).1
  rw [himg, hfix] at h
  exact h.symm

end Lemma

/-! ## Closures: each concludes its frozen target by name

Each closure below has no hypothesis. Its physical reading, that the Form is the colour wave of the prepared
whole and that its reading is the whole's colour, is conditional on the claim's atoms (CC-P01 to CC-P05,
**UNTRACED**, as claims.json assigns them); that condition belongs to the physical identification, and the
mathematics holds without it. -/

namespace Closed

/-- **The band spectrum (claim III-01-COL).** A harmonic `e^{imθ}` returns with the sign change `e^{2πim} = −1`
exactly when `m ∈ ℤ + 1/2`. Concluded from the certified `Patterns.Analysis.Colour.harmonic_twisted_iff` (the
twisted return of `e^{imθ}` at every `θ` is equivalent to `e^{2πim} = −1`, and to `m ∈ ℤ + 1/2`). Manuscript
section 2.2; `III-up.md` section III-01. The harmonic's return itself is `harmonic_twisted_iff`; the frequency
`ω_m = ν|m|` is the free equation (`Lemma.free_equation`); there is no zero mode (`Lemma.band_pos_iff`,
`band_neg_of_neg`). DERIVED on the colour Form; physical reading conditional on CC-P01
(UNTRACED). -/
theorem twisted_return_closed : Quarks.Up.Targets.Colour.twisted_return_goal := by
  intro m
  rw [← Patterns.Analysis.Colour.harmonic_twisted_iff m]
  have hsplit : ∀ θ : ℝ, (((m * (θ + 2 * π) : ℝ) : ℂ) * Complex.I) =
      ((m * θ : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I * (m : ℂ) := by
    intro θ; push_cast; ring
  constructor
  · intro h θ
    rw [hsplit θ, Complex.exp_add, h]; ring
  · intro h
    have h0 := h 0
    rw [hsplit 0] at h0
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, zero_add, Complex.exp_zero] at h0
    exact h0

/-- **The three-line wave of the prepared proton (claim III-09-COL).** In the declared colour units `M = 1`,
`ν = 2`: lines `m = 1/2, 3/2, 5/2` with `a_m = e^{iφ_m}/(√24 m)` each have `E_m = 1/6`, `J_m = 1/12` and trial
count `1/3` on the trial unit `J_* = Mν/8 = 1/4`; in all `E_C = 1/2`, `J_C = 1/4 = J_*`, trial count `1`.
`III-up.md` section III-09, the colour row; the program, block 7. The same rational arithmetic is the certified
`Patterns.Finite.Algebra.three_harmonics` (C.SPLIT.three); the readings are those of the free wave on the loop by
quadrature at every clock reading (`Lemma.three_line_on_loop`), and the same whole reading is carried by `k` lines
for every `k ≥ 1` (`Lemma.k_line_wave`): the count `1/3` per line is a preparation datum. DERIVED on the colour
Form; physical reading conditional on CC-P01-P05 as III-09's end state names them (CC-P01, CC-P02; the trial
counts on CC-P05's unit; CC-P03, CC-P04), and on the worked preparation as the colour wave of a tagged proton
(UNTRACED). -/
theorem three_line_closed : Quarks.Up.Targets.Colour.three_line_goal := by
  unfold Quarks.Up.Targets.Colour.three_line_goal
  show (∀ b ∈ ({0, 1, 2} : Finset ℤ), lineE 1 2 b (threeLine b) = 1/6 ∧ lineJ 1 2 b (threeLine b) = 1/12 ∧
      lineJ 1 2 b (threeLine b) / trialUnit 1 2 = 1/3) ∧
    waveE 1 2 {0, 1, 2} threeLine = 1/2 ∧ waveJ 1 2 {0, 1, 2} threeLine = 1/4 ∧ trialUnit 1 2 = 1/4 ∧
    waveJ 1 2 {0, 1, 2} threeLine / trialUnit 1 2 = 1
  obtain ⟨hE0, hJ0, hE1, hJ1, hE2, hJ2⟩ := Lemma.three_line_values
  obtain ⟨hE, hJ, hT⟩ := Lemma.three_line_totals
  refine ⟨?_, hE, hJ, hT, by rw [hJ, hT]; norm_num⟩
  intro b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨hE0, hJ0, by rw [hJ0, hT]; norm_num⟩
  · exact ⟨hE1, hJ1, by rw [hJ1, hT]; norm_num⟩
  · exact ⟨hE2, hJ2, by rw [hJ2, hT]; norm_num⟩

/-- **The marked reflection (claim III-22-COL).** `a_m ↦ a_{−m}` reverses the signed reading, preserves the
energy and squares to the identity, on every finite set of lines at every `M, ν`. `III-up.md` section III-22
("marked reflection `a_m ↦ a_{−m}`"); `III-antimatter.md` III-AM, the colour row. On the wave it is the
reflection of the loop about the mark, `w(τ, θ) ↦ w(τ, −θ)`, interchanging `E₊` and `E₋` (`Lemma.wave_reflect`).
DERIVED on the colour Form; physical reading (the reflection as the physical reversal) conditional on CC-P01,
CC-P02, CC-P04 and AS-P03-P09 (UNTRACED). -/
theorem reflection_closed : Quarks.Up.Targets.Colour.reflection_goal :=
  fun M ν S a => Lemma.reflection M ν S a

/-- **The occupied directional zero (claim III-29-COL).** A positive line and its reflected line in one band
with equal coefficients `1/(√24 · 1/2)` give `J_C = 0` and `E_C = 1/3`, the sum of the two line energies.
`III-up.md` section III-29, "Cancellation"; the program, block 7. The frozen statement is the band-`0` instance in
the declared units; the statement for every band, every coefficient and every `M, ν` is `Lemma.occupied_zero_band`.
It is the cancellation of a signed reading only: complete cancellation of a wave leaves no energy
(`Lemma.complete_cancellation`). DERIVED on the colour Form; physical reading conditional on CC-P01 and CC-P02
(UNTRACED), as III-29's end state names them. -/
theorem occupied_zero_closed : Quarks.Up.Targets.Colour.occupied_zero_goal := by
  unfold Quarks.Up.Targets.Colour.occupied_zero_goal
  show waveJ 1 2 {0, -1} neutralPair = 0 ∧ waveE 1 2 {0, -1} neutralPair = 1/3
  obtain ⟨hE0, hJ0, hE1, hJ1⟩ := Lemma.neutral_pair_values
  constructor
  · unfold waveJ; rw [Finset.sum_pair (by decide), hJ0, hJ1]; norm_num
  · unfold waveE; rw [Finset.sum_pair (by decide), hE0, hE1]; norm_num

/-- **The directional bound (claim III-COL-BOUND).** For `M, ν ≥ 0`, every finite set of lines has
`ν|J_C| ≤ E_C`: each line saturates `ν|J_m| = E_m` (`Lemma.nu_abs_lineJ`) and the readings add. The directional
energies `E_± = (E_C ± νJ_C)/2 ≥ 0` are `Lemma.directional_energies`. Manuscript section 2.2. The frozen
statement is on finite sets of lines; on the full finite-energy domain (`I-col.md`, (4)) it is
`Lemma.directional_bound_fe`. DERIVED on the colour Form; physical reading conditional on CC-P01 and CC-P02
(UNTRACED). -/
theorem directional_bound_closed : Quarks.Up.Targets.Colour.directional_bound_goal := by
  intro M ν hM hν S a
  unfold waveJ waveE
  calc ν * |∑ b ∈ S, lineJ M ν b (a b)| ≤ ν * ∑ b ∈ S, |lineJ M ν b (a b)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hν
    _ = ∑ b ∈ S, ν * |lineJ M ν b (a b)| := Finset.mul_sum _ _ _
    _ = ∑ b ∈ S, lineE M ν b (a b) :=
        Finset.sum_congr rfl fun b _ => Lemma.nu_abs_lineJ M ν hM hν b (a b)

/-- **UP-T08, zero free separation force (claim UP-T08-FREE).** The colour energies of two separately prepared
wholes contain no external separation `R`, so `∂_R(E_{C,1} + E_{C,2}) = 0` and the free separation work is zero.
`III-up.md` section III-12, "Two separately prepared wholes" (end state: constructed on CC-P01-P03). The Lean
statement holds for every function of the wave data alone; its content is the UNTRACED absence of `R` and `Ẋ_i`
from `S_C` (CC-P01-P03). The work over every interval of `R` is `Lemma.free_separation_work`. DERIVED, trivially,
on that selection. By rule 7 it decides nothing against the author's question on separation (`msg_113`), his
separation hint (`msg_114`) or items 4 and 5 of his unification passage, quoted in the module header: the conflict
is reported as those hints against the missing separation dependence. Physical hadronic binding is stopped at the
missing relative-support interaction `U_bind(R, ...)` (`III-up.md` Appendix D, D7), which this step does not
construct. -/
theorem free_separation_closed : Quarks.Up.Targets.Colour.free_separation_goal :=
  fun M ν S₁ S₂ a₁ a₂ R => hasDerivAt_const R (waveE M ν S₁ a₁ + waveE M ν S₂ a₂)

end Closed

/-! ## The stop: the colour whole-packet closing -/

namespace Leaf

/-- **Leaf of kind R (open), the stop of colour admission.** `III-up.md` section III-14 (the colour row:
"**Stopped at** the colour whole-packet closing, its domain and its action unit"; "The colour counterpart, as a
test of a candidate"), Appendix D, D4 ("A physical colour comparison cycle with its domain and action unit");
`I-col.md`, "Testing the possible phase closing" ("A physical comparison with transition phase
`exp(iIφ/s_C)` on this overlap would be single-valued exactly when `I/s_C ∈ ℤ`. Neither the real signed fibre on
the `θ`-circle nor the action (7) specifies such a physical comparison, its domain of complete packets or
`s_C`") and its end state (physical MS A1 "**stopped at** [the colour whole-packet action-phase closing, its domain
and its independent action calibration]"). The missing comparison, in the wave's variables: an action unit
`s_C > 0` and, on the waves `(S, a)` that are complete colour packets (`complete`, the domain), the reading compared
around the comparison cycle (`cycle`) returns in that unit: `e^{2πi·cycle(S, a)/s_C} = 1`, equivalently
`cycle(S, a)/s_C ∈ ℤ` (`Lemma.closing_form`, from the certified `chart_return_iff`). Its three unknowns are what is
not yet understood: the domain of complete colour packets (stated here on finite sets of lines; complete packets
may have infinitely many occupied bands, the finite-energy domain of `I-col.md`, (4)); the compared cycle, among the
distinct cycles the sources name, each not yet understood: III-14's directional reading `J_C = waveJ M ν S a`;
I-col (7) and (9)'s positive action `𝓘_C = waveAction M ν S a = Σ_m Mω_m|a_m|²` on the two-direction band; the
full temporal return, with action `Σ_m 2|m||b_m|² = 2E_C/ν`; and the signed spatial translation through `4π`, with
`4πJ_C/2π = 2J_C` (I-col: "These are distinct cycles"); and the unit `s_C` with an independent calibration
(CC-P05's trial unit `J_* = Mν/8` is the candidate, **UNTRACED**). The reason the free loop supplies none of them is
derived: scaling the amplitudes keeps the Form and scales every reading by `λ²`, so a solved wave carries half of
any proposed positive action unit (`Lemma.amplitude_scaling`, `Lemma.no_least_action_lines`; the certified
`no_least_action` on coefficients); no colour equation, CC-P01 to CC-P05 or any other space's closing supplies the
comparison, and no action unit is borrowed from another space. On III-14's candidate the test is proved as
mathematics (`Lemma.candidate_test`, `Lemma.candidate_waves`: a lone line at `±1/3` fails, three lines of one
direction at `±1` and a line with its reflected line at `0` pass); it decides the colour admission of separated
lines, the trial count as a baryon reading and the choice of `𝒞` over `𝒞'` (`III-up.md` D4). The observation that
would bear on it: a colour-sensitive reading on tagged wholes and antiwholes (D4). Nothing in this step assumes
it. -/
def complete_packet_closing (complete : Finset ℤ → (ℤ → ℂ) → Prop) (cycle : Finset ℤ → (ℤ → ℂ) → ℝ)
    (sC : ℝ) : Prop :=
  0 < sC ∧ ∀ (S : Finset ℤ) (a : ℤ → ℂ), complete S a →
    Complex.exp (2 * π * Complex.I * ((cycle S a / sC : ℝ) : ℂ)) = 1

end Leaf

end Quarks.Up.Colour
