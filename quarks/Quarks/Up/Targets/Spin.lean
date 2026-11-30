import Mathlib
import Quarks.Core.Types
import Quarks.Core.Evidence

/-!
# Quarks.Up.Targets.Spin (QS-02B): the frozen spin statements of the up construction

**Uncertified goals.** Proposition definitions frozen in `quarks/reports/claims.json`; QS-06 concludes each
by name. Mathematics on the spin Form (`Quarks.Core.Types.Spin`), DERIVED on the UNTRACED spin A1-A3 and
M1; the complete-packet statements are the content of C-LIFT and C-DOMAIN (UNTRACED), named in
`claims.json`. The measured-whole parity statement reads the evidence rows (TAB, used only for the
whole-spin tests, card 06).
-/

namespace Quarks.Up.Targets.Spin

open Real Quarks.Core.Types.Spin Quarks.Core.Types.Common Quarks.Core.Evidence

/-- **The prepared doublet.** The whole's lowest `k = 1` doublet `b = (√s, 0)` reads `Q_s = s`,
`S = (0, 0, s/2)` and `E_s = ω₁Q_s = √3 Ω s`. `III-up.md` section III-09, the spin row. -/
def doublet_goal : Prop :=
  ∀ (s Ω : ℝ), 0 ≤ s →
    let b : Doublet := ![((√s : ℝ) : ℂ), 0]
    action b = s ∧ Sz b = s / 2 ∧ Sx b = 0 ∧ Sy b = 0 ∧ freq Ω 1 * action b = √3 * Ω * s

/-- **Coherent shares are not additive.** Three equal coherent thirds of the doublet coefficient carry `1/3` of
the action and `1/3` of the axial spin; and three unit packets with phases `0, 2π/3, 4π/3` in one doublet
sum to `Q = 0`. There is no separate up spin reading. `III-up.md` sections III-09, III-22 and Appendix C;
the program, block 8. -/
def coherent_shares_goal : Prop :=
  (∀ b : Doublet, 3 * action (scale (1/3) b) = action b / 3 ∧ 3 * Sz (scale (1/3) b) = Sz b / 3) ∧
    action ![1 + Complex.exp (2 * π / 3 * Complex.I) + Complex.exp (4 * π / 3 * Complex.I), 0] = 0

/-- **The `2π` and `4π` turns.** A turn by `2π` acts on the doublet by `−1`, a turn by `4π` by `+1`; the
equal-arm port share `cos²(θ/4)` is `1, 0, 1` at `0, 2π, 4π`. Manuscript section 2.4; plan card QS-06. -/
def turn_goal : Prop :=
  (∀ b : Doublet, turn (2 * π) b = scale (-1) b) ∧ (∀ b : Doublet, turn (4 * π) b = b) ∧
    portShare 0 = 1 ∧ portShare (2 * π) = 0 ∧ portShare (4 * π) = 1

/-- **The complete-packet test (the content of C-LIFT on C-DOMAIN).** For `s > 0`, positive action with phase
return `e^{2πiQ/s} = 1` holds exactly when `Q = ns` with an integer `n ≥ 1`; `Q = s/3` and `s/2` fail,
`s` and `2s` pass. `III-up.md` section III-14, the spin row; the program, block 8. -/
def complete_packet_goal : Prop :=
  (∀ (Q s : ℝ), 0 < s →
      ((0 < Q ∧ Complex.exp (2 * π * Complex.I * ((Q / s : ℝ) : ℂ)) = 1) ↔ ∃ n : ℕ, 0 < n ∧ Q = n * s)) ∧
    Complex.exp (2 * π * Complex.I * ((1/3 : ℝ) : ℂ)) ≠ 1 ∧ Complex.exp (2 * π * Complex.I * ((1/2 : ℝ) : ℂ)) ≠ 1 ∧
    Complex.exp (2 * π * Complex.I * ((1 : ℝ) : ℂ)) = 1 ∧ Complex.exp (2 * π * Complex.I * ((2 : ℝ) : ℂ)) = 1

/-- **The pion's scalar branch.** The rotation-invariant `k = ℓ = 0` store obeys `ä = 0`; bounded for all
time it has `ȧ = 0`: zero spin, energy and action. `III-up.md` section III-20, "The parent has no spin
packet". -/
def scalar_store_goal : Prop :=
  ∀ (a a' : ℝ → ℝ), (∀ t, HasDerivAt a (a' t) t) → (∀ t, HasDerivAt a' 0 t) →
    (∃ B : ℝ, ∀ t, |a t| ≤ B) → ∀ t, a' t = 0

/-- **The degree-three sector.** `ω₃ − ω₁ = (√15 − √3)Ω = 2.14093…Ω` and `ω₃/ω₁ = √5`. `III-up.md` section
III-19, "On the spin space"; manuscript section 2.4. -/
def degree_three_goal : Prop :=
  (∀ Ω : ℝ, freq Ω 3 - freq Ω 1 = (√15 - √3) * Ω ∧ freq Ω 3 = √5 * freq Ω 1) ∧
    |(√15 - √3) - 2.140932| < 1e-6

/-- **UP-T04 on the measured wholes, parity and magnitude.** For every whole whose spin is measured in edition 1
(`p`, `n`, `π`), `(−1)^{2j} = (−1)^B`; and the whole's own spin wave realizes the measured `j` with
`2j = ℓ = |k| + 2h`, `j ≥ |k|/2`: for `p` and `n` the lowest `k = 1` doublet of `III-up.md` section III-09
(`h = 0`), for the pions the scalar `k = ℓ = 0` store of section III-20. `III-up.md` sections III-21 (UP-T04,
"`(−1)^{2j} = (−1)^B` and `j ≥ |k|/2` on measured wholes, with the whole's own spin wave") and III-33. -/
def measured_parity_goal : Prop :=
  (∀ (w : Whole) (j : ℕ), Row.measuredTwiceSpin w = some j → (-1 : ℤ) ^ j = (-1) ^ (Row.rosterB w).natAbs) ∧
    (∀ w ∈ ({.H01a, .H01b} : Finset Whole),
      Row.measuredTwiceSpin w = some ((1 : ℤ).natAbs + 2 * 0) ∧ (1 : ℤ).natAbs ≤ (1 + 2 * 0 : ℕ)) ∧
    ∀ w ∈ ({.H15a, .H15b, .H15c} : Finset Whole),
      Row.measuredTwiceSpin w = some ((0 : ℤ).natAbs + 2 * 0) ∧ (0 : ℤ).natAbs ≤ (0 + 2 * 0 : ℕ)

end Quarks.Up.Targets.Spin
