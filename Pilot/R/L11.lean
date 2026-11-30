import Pilot.MF.DataClosures
import Patterns.Finite.Targets

/-!
# Pilot.R.L11: the two goals the audit found false or without hypothesis (track R, 29 November 2026)

The audit's blocker L11: "`FT.sigma_c_spacing_goal` is false on the data (it states d13 + d14 = 2.420; I280 computes
d13 − 2·d14 = 0.220 − 2(−1.10) = 2.420), and `FT.spin_metric_family_goal` has no hypothesis." Here each source
statement is written faithfully and closed; the frozen goals are left unchanged.

The `Σ_c` values are track MF's, generated from `evidence/III-pat/properties_baryons.md` (lines 1994 and 2008) with
their verbatim text checked by the kernel (`Pilot.Instance.SigmaC.B104D13_text_parses`, `…B104D14_text_parses`):
evaluated listing values, **IMPORT**.
-/

open Pilot.Instance.SigmaC

/-- **Faithful statement of `I.TEST.sigmac`** (I272, I280; the audit's L11 entry). Source, I272: "For `Σ_c`,
`D_{++} + D_0 − 2D_+ = 2.420^{+0.173}_{−0.333}` MeV using B104D13 and B104D14 with conservative error bounds"; I280:
"For the second charmed expression use `D_{++} − D_0 − 2(D_+ − D_0) = 0.220 − 2(−1.10)`." With B104D13
(`D_{++} − D_0 = 0.220 ± 0.013`) and B104D14 (`D_+ − D_0 = −1.10 +0.16 −0.08`): for every three energies with those
two differences the combination is `2.420`; over the two error boxes it ranges exactly over
`[2.420 − 0.333, 2.420 + 0.173]` (the conservative bounds, both attained); and the frozen goal, read on the two
literal entries, is false. -/
def Pilot.Faithful.I_TEST_sigmac : Prop :=
  (∀ Dpp D0 Dp : ℚ, Dpp - D0 = B104D13_value → Dp - D0 = B104D14_value →
    Dpp + D0 - 2 * Dp = (Dpp - D0) - 2 * (Dp - D0) ∧ Dpp + D0 - 2 * Dp = 2420 / 1000) ∧
  (∀ x13 x14 : ℚ, B104D13_value - B104D13_errDown ≤ x13 → x13 ≤ B104D13_value + B104D13_errUp →
    B104D14_value - B104D14_errDown ≤ x14 → x14 ≤ B104D14_value + B104D14_errUp →
    2420 / 1000 - 333 / 1000 ≤ x13 - 2 * x14 ∧ x13 - 2 * x14 ≤ 2420 / 1000 + 173 / 1000) ∧
  (B104D13_value + B104D13_errUp) - 2 * (B104D14_value - B104D14_errDown) = 2420 / 1000 + 173 / 1000 ∧
  (B104D13_value - B104D13_errDown) - 2 * (B104D14_value + B104D14_errUp) = 2420 / 1000 - 333 / 1000 ∧
  ¬ Patterns.Finite.Targets.sigma_c_spacing_goal B104D13_value B104D14_value

theorem Pilot.Closed.I_TEST_sigmac : Pilot.Faithful.I_TEST_sigmac := by
  have v : B104D13_value = 220 / 1000 ∧ B104D14_value = -110 / 100 ∧ B104D13_errUp = 13 / 1000 ∧
      B104D13_errDown = 13 / 1000 ∧ B104D14_errUp = 16 / 100 ∧ B104D14_errDown = 8 / 100 := by
    simp only [B104D13_value, B104D14_value, B104D13_errUp, B104D13_errDown, B104D14_errUp, B104D14_errDown,
      Pilot.MF.Data.decQ]
    norm_num
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := v
  refine ⟨fun Dpp D0 Dp h13 h14 => ⟨by ring, ?_⟩, fun x13 x14 a b c d => ⟨?_, ?_⟩, ?_, ?_,
    Pilot.MF.Check.sigma_c_literal_entries_fail⟩
  · have : Dpp + D0 - 2 * Dp = (Dpp - D0) - 2 * (Dp - D0) := by ring
    rw [this, h13, h14, v1, v2]; norm_num
  · rw [v1, v4] at a; rw [v2, v5] at d; linarith
  · rw [v1, v3] at b; rw [v2, v6] at c; linarith
  · rw [v1, v3, v2, v6]; norm_num
  · rw [v1, v4, v2, v5]; norm_num

/-- **Faithful statement of `S.FIN.metric`** (S650-693, S717; the diagnostic metric family of `work/I-sp.md`
693-698; the audit's L11 entry). Source, I-sp 695-698: "For this diagnostic only, multiply the unit right-circle
metric by `λ²` along its generator `V = ∂_ξ` ... Thus `Δ_λ = Δ_K + (λ⁻² − 1)V²`. Since `VΦ = −ikΦ`, at `|k| = 1`
`ω₁² = Ω_λ²(2 + λ⁻²), ω₃² = Ω_λ²(14 + λ⁻²)`. All positive `λ` can reproduce one measured `ω₁ = ω₀` by choosing
`Ω_λ = ω₁/√(2 + λ⁻²)`. ... In this family two frequencies instead give `D = (ω₃² − ω₁²)/12 = Ω_λ²` and
`λ⁻² = ω₁²/D − 2` when positive. The independent degree-five prediction is `ω₅² − ω₃² = 20D`." The hypothesis is the
one the source gives: the family's dispersion `ω_ℓ² = Ω_λ²(ℓ(ℓ + 2) − 1 + λ⁻²)` at `|k| = 1` for the degrees
`ℓ = 1, 3, 5` (from `Δ_λ = Δ_K + (λ⁻² − 1)V²`, `VΦ = −ikΦ` and the round degrees `ℓ(ℓ + 2)` of S251). Under it, the
two printed frequencies, the reproduction of any `ω₁`, `D = Ω_λ²`, the inverse for `λ⁻²`, the degree-five
prediction, and the frozen goal at `D = (ω₃² − ω₁²)/12`, `λ⁻²`. -/
def Pilot.Faithful.S_FIN_metric : Prop :=
  ∀ (Ωl lam : ℝ) (omegaSq : ℕ → ℝ), 0 < Ωl → 0 < lam →
    (∀ l ∈ [1, 3, 5], omegaSq l = Ωl ^ 2 * ((l : ℝ) * ((l : ℝ) + 2) - 1 + lam⁻¹ ^ 2)) →
    omegaSq 1 = Ωl ^ 2 * (2 + lam⁻¹ ^ 2) ∧ omegaSq 3 = Ωl ^ 2 * (14 + lam⁻¹ ^ 2) ∧
    (∀ ω₁ : ℝ, 0 < ω₁ → (ω₁ / Real.sqrt (2 + lam⁻¹ ^ 2)) ^ 2 * (2 + lam⁻¹ ^ 2) = ω₁ ^ 2) ∧
    (omegaSq 3 - omegaSq 1) / 12 = Ωl ^ 2 ∧
    lam⁻¹ ^ 2 = omegaSq 1 / ((omegaSq 3 - omegaSq 1) / 12) - 2 ∧
    omegaSq 5 - omegaSq 3 = 20 * ((omegaSq 3 - omegaSq 1) / 12) ∧
    Patterns.Finite.Targets.spin_metric_family_goal omegaSq ((omegaSq 3 - omegaSq 1) / 12) (lam⁻¹ ^ 2)

theorem Pilot.Closed.S_FIN_metric : Pilot.Faithful.S_FIN_metric := by
  intro Ωl lam omegaSq hΩ hlam hd
  have h1 := hd 1 (by simp)
  have h3 := hd 3 (by simp)
  have h5 := hd 5 (by simp)
  push_cast at h1 h3 h5
  have hD : (omegaSq 3 - omegaSq 1) / 12 = Ωl ^ 2 := by rw [h1, h3]; ring
  have hΩ2 : 0 < Ωl ^ 2 := by positivity
  have hinv : lam⁻¹ ^ 2 = omegaSq 1 / ((omegaSq 3 - omegaSq 1) / 12) - 2 := by
    rw [hD, h1]; field_simp; ring
  have h5' : omegaSq 5 - omegaSq 3 = 20 * ((omegaSq 3 - omegaSq 1) / 12) := by rw [hD, h5, h3]; ring
  refine ⟨by rw [h1]; ring, by rw [h3]; ring, fun ω₁ hω => ?_, hD, hinv, h5', ⟨rfl, hinv, h5'⟩⟩
  have hpos : 0 < 2 + lam⁻¹ ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp
