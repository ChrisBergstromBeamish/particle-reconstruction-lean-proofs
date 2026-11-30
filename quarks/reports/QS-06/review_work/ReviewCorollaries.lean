import Quarks.Up.Spin

/-! Scratch checks of the QS-06 review (not a library file; nothing imports it). -/

open Quarks.Core.Types.Spin

namespace QS06Review

/-- No function of the whole spatial profile reads the axial spin of a labelled summand:
`Lemma.no_separate_up_spin` composed with `lowestProfile`. -/
example (b : Doublet) :
    ¬ ∃ G : (Doublet → ℂ) → ℝ, ∀ u v w : Doublet, u + v + w = b →
      G (Quarks.Up.Spin.lowestProfile (u + v + w)) = Sz u := by
  rintro ⟨G, h⟩
  exact Quarks.Up.Spin.Lemma.no_separate_up_spin b ⟨fun c => G (Quarks.Up.Spin.lowestProfile c), h⟩

/-- The same for the positive coherent subdivisions of `Lemma.positive_subdivisions`. -/
example (b : Doublet) (hz : Sz b ≠ 0) :
    ¬ ∃ G : (Doublet → ℂ) → ℝ, ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z = 1 →
      G (Quarks.Up.Spin.lowestProfile (scale x b + scale y b + scale z b)) = Sz (scale x b) := by
  rintro ⟨G, h⟩
  exact Quarks.Up.Spin.Lemma.positive_subdivisions b hz
    ⟨fun c => G (Quarks.Up.Spin.lowestProfile c), h⟩

/-- An action reading of zero (the scalar branch's `Qsp = 0`) never passes the complete-packet
test: III-20's "The parent has no spin packet" from `Lemma.packet_return`. -/
example (s : ℝ) (hs : 0 < s) :
    ¬ (0 < (0 : ℝ) ∧ Quarks.Up.Spin.equatorPhase (0 / s) = 1) := by
  rintro ⟨h, -⟩
  exact lt_irrefl 0 h

end QS06Review
