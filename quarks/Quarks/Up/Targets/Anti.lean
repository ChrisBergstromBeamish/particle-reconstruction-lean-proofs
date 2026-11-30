import Mathlib
import Quarks.Core.Types
import Quarks.Core.Evidence

/-!
# Quarks.Up.Targets.Anti (QS-02B): the anti-up preparation by the reversal

**Uncertified goals.** Proposition definitions frozen in `quarks/reports/claims.json`; QS-11 concludes each by
name. The reversal is the product on the separate domains
`𝒞 = (D, marked colour reflection, 1, 1, 1, 1, −1_receiver)` (`III-up.md` section III-22;
`III-antimatter.md` III-AM, equation (16)); it introduces no combined wave or common internal measure. The
product is DERIVED on AS-P03-P09 (UNTRACED); the identification of the physical antiparticle with `𝒞` is
AS-P11 (UNTRACED), named in `claims.json` where a claim uses it.
-/

namespace Quarks.Up.Targets.Anti

open Real Quarks.Core.Types Quarks.Core.Types.Common Quarks.Core.Evidence

/-- **UP-T05, UP-O3, `𝒞² = 1`.** Every factor of `𝒞` squares to the identity on displacement and momentum: `D`
on the electric value plane, the marked reflection on the colour coefficients, receiver negation on the
charge-coupling coordinate (the identity factors trivially). `III-up.md` section III-22, "Twice". -/
def involution_goal : Prop :=
  (∀ x : ℝ × ℝ, Electric.reflect (Electric.reflect x) = x) ∧
    (∀ a : ℤ → ℂ, Colour.reflectCoeff (Colour.reflectCoeff a) = a) ∧ (∀ z : ℝ, -(-z) = z)

/-- **UP-T05, the readings under `𝒞`.** `𝒞` reverses every electric circulation and the colour reading and
preserves every electric and colour energy; on the charge-coupling receiver it reverses the force at the
negated coordinate. `III-up.md` sections III-22 and III-28. -/
def reversal_readings_goal : Prop :=
  (∀ X V : ℝ × ℝ, Electric.eps (Electric.reflect X) (Electric.reflect V) = -Electric.eps X V ∧
      Electric.nsq (Electric.reflect X) = Electric.nsq X) ∧
    (∀ (M ν : ℝ) (S : Finset ℤ) (a : ℤ → ℂ),
      Colour.waveJ M ν (S.image Colour.reflectBand) (Colour.reflectCoeff a) = -Colour.waveJ M ν S a ∧
      Colour.waveE M ν (S.image Colour.reflectBand) (Colour.reflectCoeff a) = Colour.waveE M ν S a) ∧
    ∀ (K J η z : ℝ), ChargeCoupling.force K (-J) η (-z) = -ChargeCoupling.force K J η z

/-- **`𝒞` against `𝒞'` (conditional on the colour trial count as the baryon reading, CC-P05 with UP-N1).** On the
line assignment the three-line proton reads trial count `1`; under the marked reflection it reads `−1`, the
antiproton's `B`; under the identity on colour (`𝒞'`) it would read `1 ≠ −1`. `III-up.md` section III-22,
"The choice of colour factor". -/
def colour_choice_goal : Prop :=
  let a : ℤ → ℂ := fun b =>
    if b = 0 then (1 / (√24 * (1/2)) : ℝ)
    else if b = 1 then Complex.exp ((π / 2 : ℝ) * Complex.I) * ((1 / (√24 * (3/2)) : ℝ) : ℂ)
    else if b = 2 then Complex.exp ((π : ℝ) * Complex.I) * ((1 / (√24 * (5/2)) : ℝ) : ℂ)
    else 0
  let S : Finset ℤ := {0, 1, 2}
  Colour.waveJ 1 2 S a / Colour.trialUnit 1 2 = 1 ∧
    Colour.waveJ 1 2 (S.image Colour.reflectBand) (Colour.reflectCoeff a) / Colour.trialUnit 1 2 =
      (Row.rosterB .H14 : ℝ) ∧
    Colour.waveJ 1 2 S a / Colour.trialUnit 1 2 ≠ (Row.rosterB .H14 : ℝ)

/-- **The spin factor.** The rotation-equivariant conjugate-doublet map `iσ_yK` squares to `−1` on the doublet,
so it is not an involution there; `𝒞` uses the identity on spin. `III-up.md` section III-22, "The spin
factor". -/
def spin_factor_goal : Prop :=
  ∀ b : Spin.Doublet, Spin.conjDoublet (Spin.conjDoublet b) = Spin.scale (-1) b

/-- **The reversed share family.** Under `𝒞` the family `(2/3 + δ, 2/3, −1/3 − δ)` goes to
`(−2/3 − δ, −2/3, 1/3 + δ)`, with total `−1` for every `δ`. `III-up.md` section III-22, "Perturbation,
stability and energy ownership". -/
def reversed_family_goal : Prop :=
  ∀ δ : ℝ, -(2/3 + δ) = -2/3 - δ ∧ -(-1/3 - δ) = 1/3 + δ ∧ (-2/3 - δ) + (-2/3) + (1/3 + δ) = (-1 : ℝ)

/-- **III-32, the antiproton's endpoints (conditional on AS-P11's identification of `p̄` with `𝒞p`, BN-P05 with
OPL-0102 and the reversed ordering).** For any finite set of wholes with `Σ B_i = −1`, every whole with
`B ≠ 0` at rest energy at least `E_p̄`, nonnegative kinetic energies and `Σ (E_i + K_i) = E_p̄`, one whole has
`B ≠ 0`, rest energy `E_p̄` and no kinetic energy, and every other part has `B = 0` and zero energy.
`III-up.md` section III-32. -/
def antiproton_endpoint_goal : Prop :=
  ∀ (n : ℕ) (B : Fin n → ℤ) (E K : Fin n → ℝ) (Ep : ℝ), 0 < Ep →
    (∀ i, B i ≠ 0 → Ep ≤ E i) → (∀ i, 0 ≤ E i ∧ 0 ≤ K i) → ∑ i, B i = -1 → ∑ i, (E i + K i) = Ep →
    ∃ i, B i ≠ 0 ∧ E i = Ep ∧ K i = 0 ∧ ∀ j, j ≠ i → B j = 0 ∧ E j = 0 ∧ K j = 0

/-- **III-29, self-conjugacy.** A linearly polarized electric wave along the axis that `D` fixes satisfies
`Du = u` with zero circulation; the circulating neutral wave `(+2/3, −2/3)` in modes `1, 2` is sent by `D` to
`(−2/3, +2/3)`, a different wave. On the colour loop a band-neutral pair with `a_m = a_{−m}` is fixed by the
marked reflection. `III-up.md` section III-29, "Self-conjugate neutral wholes". -/
def self_conjugacy_goal : Prop :=
  (∀ (n : ℕ) (I φ τ : ℝ), Electric.reflect (Electric.lineX n I φ 0 τ) = Electric.lineX n I φ 0 τ ∧
      Electric.eps (Electric.lineX n I φ 0 τ) (Electric.lineV n I φ 0 τ) = 0) ∧
    (∀ τ : ℝ,
      Electric.reflect (Electric.circX 1 (2/3) 0 τ) = Electric.circX 1 (-2/3) 0 τ ∧
      Electric.reflect (Electric.circX 2 (-2/3) 0 τ) = Electric.circX 2 (2/3) 0 τ) ∧
    ∀ (c : ℂ), Colour.reflectCoeff (fun b => if b = 0 ∨ b = -1 then c else 0) =
      (fun b => if b = 0 ∨ b = -1 then c else 0)

end Quarks.Up.Targets.Anti
