import DeltaSpin

/-! # Open physical targets for DELTA-1

These predicates specify tests on a rate and on centre histories supplied by
the encounter dynamics. The certified library does not import this module.
-/

namespace DeltaSpin.Targets

open MeasureTheory

noncomputable section

abbrev Position := EuclideanSpace ℝ (Fin 3)

/-- Beam-relative direction extracted from the pion's two successive centres. -/
def directionCosine (beam : Position) (centre : ℤ → Position) : ℝ :=
  let d := centre 1 - centre 0
  inner ℝ beam d / (‖beam‖ * ‖d‖)

/-- Candidate response on the pure tagged branch. Deriving the finite joint
event rate, its support and the daughter histories from the input waves is R.
The measure includes the cross-section scale. Angles are integrated over azimuth. -/
def taggedResponse {Ω : Type*} [MeasurableSpace Ω] (rate : Measure Ω)
    (centre : Ω → ℤ → Position) (beam : Position) (shape : ℝ → ℝ) : Prop :=
  beam ≠ 0 ∧ rate Set.univ < ⊤ ∧ rate {ω | centre ω 1 = centre ω 0} = 0 ∧
    Measurable (fun ω => directionCosine beam (centre ω)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 →
      (rate {ω | directionCosine beam (centre ω) ∈ Set.Icc a b}).toReal =
        C * ∫ x in a..b, shape x

/-- The two-sector comparison requested for the observed whole. -/
def distinguishesOneAndThree (compatibleWithRows : ℕ → Prop) : Prop :=
  compatibleWithRows 3 ∧ ¬ compatibleWithRows 1

/-- A magnitude identification on the sector domain of the actual
preparation. If the formation map admits only one and three, the competing
degree is exactly the one in the two-sector comparison above. -/
def magnitudeGoal (admitted compatibleWithRows : ℕ → Prop) : Prop :=
  admitted 3 ∧ compatibleWithRows 3 ∧
    ∀ ℓ, admitted ℓ → compatibleWithRows ℓ → ℓ = 3

end

end DeltaSpin.Targets
