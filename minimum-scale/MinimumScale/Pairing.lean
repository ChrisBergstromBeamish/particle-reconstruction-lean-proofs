import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# MS (13)–(26), for one space and one observer

HINT, msg_714, 28 November 2026: "Yes, and remember that our premise that it
collapses everywhere at once and separately in each internal dimension"
HINT, msg_864, 30 November 2026: "We needed a minimum distance in space and time
so that the internal spaces of the particle didn't interfere with themselves."

A mode measure includes counting measure (the published sum). A2 supplies its
finite first moment. A3 specifies the candidate coefficients, A4 tests this
pairing, A5 bounds the external wavenumber. A6 and A7 concern one declared
class. Existence of a successor (A8) is independent.
-/

namespace MinimumScale.MS

open MeasureTheory
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}

/-- One registered modal family. The energy belongs to its wave.
The integral formulation also covers a continuous mode measure. -/
structure Packet (μ : Measure ι) where
  b : ι → ℂ
  k : ι → Space
  ω : ι → ℝ
  measurable_b : Measurable b
  measurable_projection : ∀ x : Space, Measurable fun j => ⟪k j, x⟫
  measurable_ω : Measurable ω
  nonneg_ω : ∀ j, 0 ≤ ω j
  action_finite : Integrable (fun j => ‖b j‖ ^ 2) μ
  energy_finite : Integrable (fun j => ω j * ‖b j‖ ^ 2) μ

namespace Packet

variable (P : Packet μ)

noncomputable def Q := ∫ j, ‖P.b j‖ ^ 2 ∂μ
noncomputable def E := ∫ j, P.ω j * ‖P.b j‖ ^ 2 ∂μ
noncomputable def share (j : ι) := ‖P.b j‖ ^ 2 / P.Q
noncomputable def phase (x : Space) (t : ℝ) (j : ι) := ⟪P.k j, x⟫ - P.ω j * t
noncomputable def phasor (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ)
noncomputable def pairing (x : Space) (t : ℝ) : ℂ :=
  ∫ j, P.share j • phasor (P.phase x t j) ∂μ

theorem share_integrable : Integrable P.share μ := P.action_finite.div_const _
theorem share_nonneg (hQ : 0 < P.Q) (j : ι) : 0 ≤ P.share j :=
  div_nonneg (sq_nonneg _) hQ.le

theorem shares_one (hQ : 0 < P.Q) : ∫ j, P.share j ∂μ = 1 := by
  unfold share
  rw [integral_div]
  exact div_self hQ.ne'

theorem weighted_frequency :
    Integrable (fun j => P.share j * P.ω j) μ ∧
    ∫ j, P.share j * P.ω j ∂μ = P.E / P.Q := by
  have eqn : (fun j => P.share j * P.ω j) = fun j => (P.ω j * ‖P.b j‖ ^ 2) / P.Q := by
    funext j
    unfold share
    ring
  rw [eqn]
  exact ⟨P.energy_finite.div_const _, integral_div ..⟩

/-- The canonical old/new pairing, normalized by the incoming action (A3). -/
theorem canonical_pairing (x : Space) (t : ℝ) (next : ι → ℂ)
    (hA3 : ∀ j, next j = P.b j * phasor (P.phase x t j)) :
    (∫ j, (starRingEnd ℂ) (P.b j) * next j ∂μ) / (P.Q : ℂ) = P.pairing x t := by
  rw [← integral_div, pairing]
  apply integral_congr_ae
  filter_upwards with j
  rw [hA3, ← mul_assoc, Complex.conj_mul']
  simp only [share, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
  ring

theorem phasor_norm (θ : ℝ) : ‖phasor θ‖ = 1 := by
  rw [phasor, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem chord_bound (θ : ℝ) : ‖1 - phasor θ‖ ≤ |θ| := by
  rw [norm_sub_rev]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem integrable_phases (x : Space) (t : ℝ) (hQ : 0 < P.Q) :
    Integrable (fun j => P.share j • phasor (P.phase x t j)) μ := by
  have hθ : Measurable (P.phase x t) :=
    (P.measurable_projection x).sub (P.measurable_ω.mul_const _)
  have he : Measurable (fun j => phasor (P.phase x t j)) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hθ))
  apply P.share_integrable.mono'
    (P.share_integrable.aestronglyMeasurable.smul he.aestronglyMeasurable)
  filter_upwards with j
  simp [Real.norm_eq_abs, abs_of_nonneg (P.share_nonneg hQ j), phasor_norm]

/-- The integral has exactly the published sum on a finite or countable mode family. -/
theorem counting_pairing [Countable ι] [MeasurableSingletonClass ι]
    (S : Packet (Measure.count : Measure ι)) (x : Space) (t : ℝ) (hQ : 0 < S.Q) :
    S.pairing x t = ∑' j, (S.share j : ℂ) * phasor (S.phase x t j) := by
  rw [pairing, integral_countable (S.integrable_phases x t hQ)]
  simp [measureReal_def, Complex.real_smul]

/-- MS (17)–(22). The pointwise bound can be a pure time bound or the A5 mixed bound. -/
theorem phase_estimate (x : Space) (t D : ℝ) (hQ : 0 < P.Q)
    (hphase : ∀ j, |P.phase x t j| ≤ P.ω j * D) :
    ‖1 - P.pairing x t‖ ≤ ∫ j, P.share j * |P.phase x t j| ∂μ ∧
    ∫ j, P.share j * |P.phase x t j| ∂μ ≤ (P.E / P.Q) * D := by
  have hθ : Measurable (P.phase x t) :=
    (P.measurable_projection x).sub (P.measurable_ω.mul_const _)
  have hunit := P.share_integrable.smul_const (1 : ℂ)
  have hw := P.integrable_phases x t hQ
  have hd := P.weighted_frequency.1.mul_const D
  have hbound j : P.share j * |P.phase x t j| ≤ P.share j * P.ω j * D := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hphase j) (P.share_nonneg hQ j)
  have hθint : Integrable (fun j => P.share j * |P.phase x t j|) μ := by
    apply hd.mono' (P.share_integrable.aestronglyMeasurable.mul (continuous_abs.measurable.comp hθ).aestronglyMeasurable)
    filter_upwards with j
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.share_nonneg hQ j)] using hbound j
  have hone : (∫ j, P.share j • (1 : ℂ) ∂μ) = 1 := by
    rw [integral_smul_const, P.shares_one hQ, one_smul]
  constructor
  · calc
      ‖1 - P.pairing x t‖ =
          ‖∫ j, P.share j • (1 : ℂ) - P.share j • phasor (P.phase x t j) ∂μ‖ := by
            rw [integral_sub hunit hw, hone, pairing]
      _ ≤ _ := norm_integral_le_integral_norm _
      _ ≤ _ := by
        apply integral_mono (hunit.sub hw).norm hθint
        intro j
        change ‖P.share j • (1 : ℂ) - P.share j • phasor (P.phase x t j)‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (P.share_nonneg hQ j)]
        exact mul_le_mul_of_nonneg_left (chord_bound _) (P.share_nonneg hQ j)
  · calc
      _ ≤ _ := integral_mono hθint hd hbound
      _ = _ := by rw [integral_mul_const, P.weighted_frequency.2]

theorem spatial_phase (x : Space) (t : ℝ) {c : ℝ}
    (hA5 : ∀ j, ‖P.k j‖ ≤ P.ω j / c) (j : ι) :
    |P.phase x t j| ≤ P.ω j * (|t| + ‖x‖ / c) := by
  calc
    _ ≤ |⟪P.k j, x⟫| + |P.ω j * t| := abs_sub _ _
    _ ≤ (P.ω j / c) * ‖x‖ + P.ω j * |t| := by
      rw [abs_mul, abs_of_nonneg (P.nonneg_ω j)]
      exact add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hA5 j) (norm_nonneg x))) le_rfl
    _ = _ := by ring

theorem admission_gap (x : Space) (t : ℝ) {η : ℝ} (hA4 : ‖P.pairing x t‖ ≤ η) :
    1 - η ≤ ‖1 - P.pairing x t‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (P.pairing x t)
  rw [norm_one] at h
  linarith

/-- MS (25), including mixed displacements of either time sign. -/
theorem packet_step (x : Space) (t : ℝ) {c η : ℝ}
    (hc : 0 < c) (hQ : 0 < P.Q) (hE : 0 < P.E)
    (hA4 : ‖P.pairing x t‖ ≤ η) (hA5 : ∀ j, ‖P.k j‖ ≤ P.ω j / c) :
    (1 - η) * P.Q * c / P.E ≤ ‖x‖ + c * |t| := by
  obtain ⟨h₁, h₂⟩ := P.phase_estimate x t _ hQ (P.spatial_phase x t hA5)
  have h := (P.admission_gap x t hA4).trans (h₁.trans h₂)
  apply (div_le_iff₀ hE).mpr
  field_simp [hQ.ne', hc.ne'] at h
  linarith

/-- The implication from A1 used by MS. No per-mode integrality enters. -/
theorem action_floor {s : ℝ} (hs : 0 < s) (hA1 : ∃ n : ℕ+, P.Q = (n : ℝ) * s) :
    s ≤ P.Q := by
  obtain ⟨n, hn⟩ := hA1
  have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.property
  rw [hn]
  exact le_mul_of_one_le_left hs.le h

/-- MS (26) uses only the floor part of A1. Any separately established sector floor works. -/
theorem uniform_floor (x : Space) (t : ℝ) {s c cap η ηmax : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hq : s ≤ P.Q)
    (hA4 : ‖P.pairing x t‖ ≤ η) (hA5 : ∀ j, ‖P.k j‖ ≤ P.ω j / c)
    (hA6 : 0 < P.E ∧ P.E ≤ cap) (hA7 : η ≤ ηmax ∧ ηmax < 1) :
    0 < (1 - ηmax) * s * c / cap ∧
    (1 - ηmax) * s * c / cap ≤ ‖x‖ + c * |t| := by
  have hcap := hA6.1.trans_le hA6.2
  have hmargin := sub_pos.mpr hA7.2
  constructor
  · positivity
  · apply le_trans _ (P.packet_step x t hc (hs.trans_le hq) hA6.1 hA4 hA5)
    have hη : 0 ≤ 1 - η := by linarith [hA7.1, hA7.2]
    calc
      _ ≤ (1 - η) * P.Q * c / cap := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul (sub_le_sub_left hA7.1 1) hq hs.le hη) hc.le) hcap.le
      _ ≤ _ := div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg hη (hs.le.trans hq)) hc.le) hA6.1 hA6.2

/-- MS (26) on the published A1 (calibrated whole packet), A2–A7. -/
theorem ms26 (x : Space) (t : ℝ) {s c cap η ηmax : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hA1 : ∃ n : ℕ+, P.Q = (n : ℝ) * s)
    (hA4 : ‖P.pairing x t‖ ≤ η) (hA5 : ∀ j, ‖P.k j‖ ≤ P.ω j / c)
    (hA6 : 0 < P.E ∧ P.E ≤ cap) (hA7 : η ≤ ηmax ∧ ηmax < 1) :
    0 < (1 - ηmax) * s * c / cap ∧
    (1 - ηmax) * s * c / cap ≤ ‖x‖ + c * |t| :=
  P.uniform_floor x t hs hc (P.action_floor hs hA1) hA4 hA5 hA6 hA7

/-- For a fixed common frequency a pure delay leaves the pairing of modulus one. -/
theorem common_frequency (t Ω : ℝ) (hQ : 0 < P.Q) (hΩ : ∀ j, P.ω j = Ω) :
    ‖P.pairing 0 t‖ = 1 := by
  simp only [pairing, phase, inner_zero_right, zero_sub, hΩ, integral_smul_const,
    P.shares_one hQ, one_smul, phasor_norm]

/-- MS (29), the Euclidean reading of the same four length coordinates. -/
theorem euclidean_step {r t c B : ℝ} (h : B ≤ r + c * |t|) :
    B / Real.sqrt 2 ≤ Real.sqrt (r ^ 2 + (c * t) ^ 2) := by
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hx := Real.sq_sqrt (show 0 ≤ r ^ 2 + (c * t) ^ 2 by positivity)
  have hd : 0 ≤ Real.sqrt (r ^ 2 + (c * t) ^ 2) * Real.sqrt 2 := by positivity
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
  apply h.trans
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hd
  rw [mul_pow, hx, h₂]
  have hsq := sq_abs t
  nlinarith [sq_nonneg (r - c * |t|), congrArg (fun z : ℝ => c ^ 2 * z) hsq]

/-- MS (32), before the uniform substitution. The time comparison requires no spatial bound. -/
theorem pure_time (t : ℝ) {η : ℝ} (hQ : 0 < P.Q) (hE : 0 < P.E)
    (hA4 : ‖P.pairing 0 t‖ ≤ η) : (1 - η) * P.Q / P.E ≤ |t| := by
  have hθ j : |P.phase 0 t j| ≤ P.ω j * |t| := by
    simp [phase, abs_mul, abs_of_nonneg (P.nonneg_ω j)]
  obtain ⟨h₁, h₂⟩ := P.phase_estimate 0 t _ hQ hθ
  have h := (P.admission_gap 0 t hA4).trans (h₁.trans h₂)
  apply (div_le_iff₀ hE).mpr
  field_simp [hQ.ne'] at h
  linarith

/-- The same free-mode family with scaled raw canonical coefficients. -/
noncomputable def rescale (d : ℝ) : Packet μ where
  b := fun j => d • P.b j
  k := P.k
  ω := P.ω
  measurable_b := P.measurable_b.const_smul d
  measurable_projection := P.measurable_projection
  measurable_ω := P.measurable_ω
  nonneg_ω := P.nonneg_ω
  action_finite := by simpa [norm_smul, mul_pow] using P.action_finite.const_mul (d ^ 2)
  energy_finite := by
    simpa [norm_smul, mul_pow, mul_left_comm] using P.energy_finite.const_mul (d ^ 2)

/-- A4's normalized overlap cannot by itself fix a positive action. Scaling b
preserves every tested phase pairing, and scales Q and E by precisely d². -/
theorem rescaled_comparison {d : ℝ} (hd : 0 < d) :
    (P.rescale d).Q = d ^ 2 * P.Q ∧ (P.rescale d).E = d ^ 2 * P.E ∧
    ∀ x t, (P.rescale d).pairing x t = P.pairing x t := by
  have hq : (P.rescale d).Q = d ^ 2 * P.Q := by
    simp [Q, rescale, mul_pow, integral_const_mul]
  refine ⟨hq, ?_, fun x t => ?_⟩
  · simp [E, rescale, mul_pow, mul_left_comm, integral_const_mul]
  · unfold pairing
    apply integral_congr_ae
    filter_upwards with j
    have hw : (P.rescale d).share j = P.share j := by
      change ‖d • P.b j‖ ^ 2 / (P.rescale d).Q = ‖P.b j‖ ^ 2 / P.Q
      rw [hq, norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_pow,
        mul_div_mul_left _ _ (pow_ne_zero 2 hd.ne')]
    rw [hw]
    rfl

theorem smaller_action_same_pairing (hQ : 0 < P.Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Packet μ, 0 < S.Q ∧ S.Q < ε ∧ ∀ x t, S.pairing x t = P.pairing x t := by
  let d := Real.sqrt (ε / (2 * P.Q))
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hq, _, hA⟩ := P.rescaled_comparison hd
  have half : (P.rescale d).Q = ε / 2 := by
    rw [hq, show d ^ 2 = ε / (2 * P.Q) from Real.sq_sqrt (by positivity)]
    field_simp
  exact ⟨P.rescale d, by rw [half]; positivity, by rw [half]; linarith, hA⟩

end Packet
end MinimumScale.MS
