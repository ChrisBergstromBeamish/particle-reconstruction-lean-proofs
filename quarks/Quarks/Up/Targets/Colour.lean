import Mathlib
import Quarks.Core.Types

/-!
# Quarks.Up.Targets.Colour (QS-02B): the frozen colour statements of the up construction

**Uncertified goals.** Proposition definitions frozen in `quarks/reports/claims.json`; QS-04 concludes each
by name. Mathematics on the colour Form (`Quarks.Core.Types.Colour`), DERIVED on the UNTRACED selections
CC-P01-P05; the trial-count readings use CC-P05's trial unit `J_* = Mν/8`. Model units `M = 1`, `ν = 2`
(`III-up.md` section III-18, block 7).
-/

namespace Quarks.Up.Targets.Colour

open Real Quarks.Core.Types.Colour

/-- **The band spectrum.** A harmonic `e^{imθ}` returns with the sign change `e^{2πim} = −1` exactly when
`m ∈ ℤ + 1/2`. Manuscript section 2.2; `III-up.md` section III-01, the colour entry. -/
def twisted_return_goal : Prop :=
  ∀ m : ℝ, Complex.exp (2 * π * Complex.I * (m : ℂ)) = -1 ↔ ∃ b : ℤ, m = b + 1 / 2

/-- **The three-line wave of the prepared proton.** Lines `m = 1/2, 3/2, 5/2` (band indices `0, 1, 2`) with
`a_m = e^{iφ_m}/(√24 m)`, phases `(0, π/2, π)`: each line has `E_m = 1/6`, `J_m = 1/12` and trial count
`1/3`; in all `E_C = 1/2`, `J_C = 1/4 = J_*` and trial count `1`. `III-up.md` section III-09, the colour
row; the program, block 7. -/
def three_line_goal : Prop :=
  let a : ℤ → ℂ := fun b =>
    if b = 0 then (1 / (√24 * (1/2)) : ℝ)
    else if b = 1 then Complex.exp ((π / 2 : ℝ) * Complex.I) * ((1 / (√24 * (3/2)) : ℝ) : ℂ)
    else if b = 2 then Complex.exp ((π : ℝ) * Complex.I) * ((1 / (√24 * (5/2)) : ℝ) : ℂ)
    else 0
  (∀ b ∈ ({0, 1, 2} : Finset ℤ), lineE 1 2 b (a b) = 1/6 ∧ lineJ 1 2 b (a b) = 1/12 ∧
      lineJ 1 2 b (a b) / trialUnit 1 2 = 1/3) ∧
    waveE 1 2 {0, 1, 2} a = 1/2 ∧ waveJ 1 2 {0, 1, 2} a = 1/4 ∧ trialUnit 1 2 = 1/4 ∧
    waveJ 1 2 {0, 1, 2} a / trialUnit 1 2 = 1

/-- **The marked reflection.** `a_m ↦ a_{−m}` reverses the signed reading, preserves the energy and squares to
the identity. `III-up.md` section III-22 ("marked reflection `a_m ↦ a_{−m}`"); `III-antimatter.md` III-AM,
the colour row. -/
def reflection_goal : Prop :=
  ∀ (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ),
    waveJ M ν (S.image reflectBand) (reflectCoeff a) = -waveJ M ν S a ∧
      waveE M ν (S.image reflectBand) (reflectCoeff a) = waveE M ν S a ∧
      reflectCoeff (reflectCoeff a) = a ∧ (S.image reflectBand).image reflectBand = S

/-- **The occupied directional zero.** A positive line and its reflected line in one band with equal
coefficients give `J_C = 0` and `E_C = 1/3`, the sum of the two line energies. `III-up.md` section III-29,
"Cancellation"; the program, block 7. -/
def occupied_zero_goal : Prop :=
  let a : ℤ → ℂ := fun b => if b = 0 ∨ b = -1 then ((1 / (√24 * (1/2)) : ℝ) : ℂ) else 0
  waveJ 1 2 {0, -1} a = 0 ∧ waveE 1 2 {0, -1} a = 1/3

/-- **The directional bound.** `E_± = (E ± νJ_C)/2 ≥ 0`, so `ν|J_C| ≤ E_C`. Manuscript section 2.2. -/
def directional_bound_goal : Prop :=
  ∀ (M ν : ℝ), 0 ≤ M → 0 ≤ ν → ∀ (S : Finset ℤ) (a : ℤ → ℂ), ν * |waveJ M ν S a| ≤ waveE M ν S a

/-- **UP-T08, zero free separation force.** The colour action of two separately prepared wholes contains no
external separation `R`, so `∂_R(E_{C,1} + E_{C,2}) = 0` and the free separation work is zero.
`III-up.md` section III-12, "Two separately prepared wholes" (end state: constructed on CC-P01-P03). -/
def free_separation_goal : Prop :=
  ∀ (M ν : ℝ) (S₁ S₂ : Finset ℤ) (a₁ a₂ : ℤ → ℂ) (R : ℝ),
    HasDerivAt (fun _ : ℝ => waveE M ν S₁ a₁ + waveE M ν S₂ a₂) 0 R

end Quarks.Up.Targets.Colour
