import Mathlib
import Pilot.MA.Shared
import Pilot.MA.Leaves

/-!
# Pilot.MA.ProofsParseval: completeness of the sine and cosine systems on `[0, L]`

Mathematics only.  The odd extension `sign(x) g(|x|)` (sine system) and the even extension
`g(|x|)` (cosine system) to `[-L, L]`, mathlib's Parseval `hasSum_sq_fourierCoeffOn` there, the
coefficients by splitting `∫_{-L}^{L}` at `0`, and the transfer of the `ℤ`-indexed sum to `ℕ`.
One transfer lemma serves both leaves.
-/

open Set Real MeasureTheory intervalIntegral

namespace Pilot.MA.AuxP

/-- The exponential `e_n(x) = exp(-iπnx/L)` of period `2L`. -/
noncomputable def ex (L : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((((-(π * n * x / L)) : ℝ) : ℂ) * Complex.I)

lemma ex_norm (L : ℝ) (n : ℤ) (x : ℝ) : ‖ex L n x‖ = 1 := by
  unfold ex; exact Complex.norm_exp_ofReal_mul_I _

lemma ex_cont (L : ℝ) (n : ℤ) : Continuous (ex L n) := by unfold ex; fun_prop

/-- `e_n(x) − e_n(−x) = −2i sin(πnx/L)` and `e_n(x) + e_n(−x) = 2 cos(πnx/L)`. -/
lemma ex_sub (L : ℝ) (n : ℤ) (x : ℝ) :
    ex L n x - ex L n (-x) = -2 * Complex.I * ((Real.sin (π * n * x / L) : ℝ) : ℂ) := by
  unfold ex
  rw [Complex.ofReal_sin]
  rw [Complex.sin]
  have : (((-(π * n * -x / L)) : ℝ) : ℂ) = ((π * n * x / L : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma ex_add (L : ℝ) (n : ℤ) (x : ℝ) :
    ex L n x + ex L n (-x) = 2 * ((Real.cos (π * n * x / L) : ℝ) : ℂ) := by
  unfold ex
  rw [Complex.ofReal_cos, Complex.cos]
  have : (((-(π * n * -x / L)) : ℝ) : ℂ) = ((π * n * x / L : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  push_cast
  ring_nf

/-- The coefficient on `[-L, L]` in exponential form. -/
lemma coeff_sym (L : ℝ) (hL : 0 < L) (F : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn (by linarith : -L < L) F n =
      ((1 / (2 * L) : ℝ) : ℂ) * ∫ x in (-L)..L, F x * ex L n x := by
  rw [fourierCoeffOn_eq_integral, Complex.real_smul]
  have e : (1 / (L - -L) : ℝ) = 1 / (2 * L) := by ring_nf
  rw [e]
  congr 1
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  simp only [fourier_coe_apply, smul_eq_mul, ex]
  rw [mul_comm]
  congr 2
  push_cast
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp
  ring

/-- Interval integrability of a function bounded and measurable on `[a, b]`. -/
lemma ii_bdd {E : Type*} [NormedAddCommGroup E] {h : ℝ → E} (hm : AEStronglyMeasurable h volume)
    {a b C : ℝ} (hab : a ≤ b)
    (hC : ∀ x ∈ Icc a b, ‖h x‖ ≤ C) : IntervalIntegrable h volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact Measure.integrableOn_of_bounded (by simp) hm
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => hC x (Ioc_subset_Icc_self hx)))

/-- `∫_{-L}^{L} h = ∫₀ᴸ (h x + h(-x))`. -/
lemma split_sym {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℝ} {h : ℝ → E} (h1 : IntervalIntegrable h volume (-L) 0)
    (h2 : IntervalIntegrable h volume 0 L) (h3 : IntervalIntegrable (fun x => h (-x)) volume 0 L) :
    ∫ x in (-L)..L, h x = ∫ x in (0:ℝ)..L, (h x + h (-x)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ x in (0:ℝ)..L, h (-x) = ∫ x in (-L)..0, h x := by
    rw [intervalIntegral.integral_comp_neg]; simp
  rw [intervalIntegral.integral_add h2 h3, hneg, add_comm]

/-- **The shared transfer.**  Parseval on `[-L, L]` for an extension `F` whose coefficients have
norms `|S n|/L`, with `|S(-n)| = |S n|`, `S 0 = 0` and `∫_{-L}^{L}‖F‖² = 2I`, gives
`Σ_{m≥0} 2 S_{m+1}²/L = I`. -/
lemma parseval_transfer {L : ℝ} (hL : 0 < L) (F : ℝ → ℂ) (hFm : AEStronglyMeasurable F volume)
    (C : ℝ) (hC : ∀ x ∈ Ioc (-L) L, ‖F x‖ ≤ C) (S : ℤ → ℝ)
    (hcoef : ∀ n, ‖fourierCoeffOn (by linarith : -L < L) F n‖ = |S n| / L)
    (heven : ∀ n : ℤ, |S (-n)| = |S n|) (h0 : S 0 = 0) (I : ℝ)
    (hI : ∫ x in (-L)..L, ‖F x‖ ^ 2 = 2 * I) :
    HasSum (fun m : ℕ => 2 * S ((m : ℤ) + 1) ^ 2 / L) I := by
  have hP := hasSum_sq_fourierCoeffOn (by linarith : -L < L)
    (Pilot.MA.Shared.memLp_two_of_bound hFm.restrict C hC)
  rw [hI, smul_eq_mul] at hP
  simp_rw [hcoef] at hP
  have h1 := hP.nat_add_neg
  have hval : (L - -L)⁻¹ * (2 * I) + (|S 0| / L) ^ 2 = I / L := by
    rw [h0, abs_zero, zero_div]; field_simp; ring
  rw [hval] at h1
  have h2 : HasSum (fun n : ℕ => 2 * S n ^ 2 / L ^ 2) (I / L) := by
    convert h1 using 1
    funext n
    rw [heven, div_pow, sq_abs]; ring
  have h3 := (hasSum_nat_add_iff' 1).2 h2
  simp only [Finset.sum_range_one, Nat.cast_zero, h0, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_div, sub_zero] at h3
  have h4 := h3.mul_left L
  convert h4 using 1
  · funext m; push_cast; field_simp
  · field_simp

lemma measurable_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma sign_abs_eq {x : ℝ} (hx : 0 < x) : Real.sign x = 1 := Real.sign_of_pos hx

end Pilot.MA.AuxP

namespace Pilot.Proof.MA

open Pilot.MA.AuxP

/-- Completeness of the sine system on `[0, L]` (Parseval for the odd extension). -/
theorem sine_parseval : Pilot.Leaf.MA.sine_parseval := by
  intro L hL g hg
  set F : ℝ → ℂ := fun x => ((Real.sign x : ℝ) : ℂ) * ((g |x| : ℝ) : ℂ) with hF
  have hFm : AEStronglyMeasurable F volume :=
    ((Complex.measurable_ofReal.comp measurable_sign).mul
      (Complex.measurable_ofReal.comp (hg.comp continuous_abs).measurable)).aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hg.comp continuous_abs).continuousOn (s := Icc (-L) L))
  have hsign : ∀ x, |Real.sign x| ≤ 1 := fun x => by
    rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num
  have hFb : ∀ x ∈ Icc (-L) L, ‖F x‖ ≤ C := fun x hx => by
    simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := hC x hx
    simp only [Function.comp, Real.norm_eq_abs] at this
    calc |Real.sign x| * |g (|x|)| ≤ 1 * |g (|x|)| := by gcongr; exact hsign x
      _ ≤ C := by linarith
  have hodd : ∀ x, F (-x) = -F x := fun x => by
    simp only [hF, Real.sign_neg, abs_neg]; push_cast; ring
  set S : ℤ → ℝ := fun n => ∫ x in (0:ℝ)..L, g x * Real.sin (π * n * x / L) with hS
  have hii : ∀ n : ℤ, ∀ a b, -L ≤ a → a ≤ b → b ≤ L →
      IntervalIntegrable (fun x => F x * ex L n x) volume a b := by
    intro n a b ha hab hb
    refine ii_bdd (hFm.mul (ex_cont L n).aestronglyMeasurable) hab (C := C) (fun x hx => ?_)
    rw [Pi.mul_apply, norm_mul, ex_norm, mul_one]
    exact hFb x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hii' : ∀ n : ℤ, IntervalIntegrable (fun x => F (-x) * ex L n (-x)) volume 0 L := by
    intro n
    have e : (fun x => F (-x) * ex L n (-x)) = fun x => -F x * ex L n (-x) := by
      funext x; rw [hodd]
    rw [e]
    refine ii_bdd (hFm.neg.mul ((ex_cont L n).comp continuous_neg).aestronglyMeasurable) hL.le
      (C := C) (fun x hx => ?_)
    rw [Pi.mul_apply, Pi.neg_apply, norm_mul, norm_neg, Function.comp_apply, ex_norm, mul_one]
    exact hFb x ⟨by linarith [hx.1], hx.2⟩
  have hcoef : ∀ n, ‖fourierCoeffOn (by linarith : -L < L) F n‖ = |S n| / L := by
    intro n
    rw [coeff_sym L hL F n, split_sym (hii n (-L) 0 le_rfl (by linarith) (by linarith))
      (hii n 0 L (by linarith) hL.le le_rfl) (hii' n)]
    have e : ∫ x in (0:ℝ)..L, (F x * ex L n x + F (-x) * ex L n (-x)) =
        -2 * Complex.I * ((S n : ℝ) : ℂ) := by
      have e1 : ∀ x ∈ uIcc (0:ℝ) L, F x * ex L n x + F (-x) * ex L n (-x) =
          -2 * Complex.I * ((g x * Real.sin (π * n * x / L) : ℝ) : ℂ) := by
        intro x hx
        rw [uIcc_of_le hL.le] at hx
        rw [hodd, neg_mul, ← sub_eq_add_neg, ← mul_sub, ex_sub]
        rcases eq_or_lt_of_le hx.1 with h0 | hpos
        · subst h0; simp [hF]
        · simp only [hF, Real.sign_of_pos hpos, abs_of_pos hpos]; push_cast; ring
      rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal]
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * L))]
    norm_num
    field_simp
  have heven : ∀ n : ℤ, |S (-n)| = |S n| := by
    intro n
    have : S (-n) = -S n := by
      simp only [hS, Int.cast_neg]
      rw [← intervalIntegral.integral_neg]
      congr 1; funext x
      rw [show π * -(n:ℝ) * x / L = -(π * n * x / L) by ring, Real.sin_neg]; ring
    rw [this, abs_neg]
  have h0 : S 0 = 0 := by simp [hS]
  have hI : ∫ x in (-L)..L, ‖F x‖ ^ 2 = 2 * ∫ x in (0:ℝ)..L, g x ^ 2 := by
    have hm2 : AEStronglyMeasurable (fun x => ‖F x‖ ^ 2) volume := hFm.norm.pow 2
    have hb2 : ∀ x ∈ Icc (-L) L, ‖‖F x‖ ^ 2‖ ≤ C ^ 2 := fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hFb x hx) 2
    have e0 : (fun x => ‖F (-x)‖ ^ 2) = fun x => ‖F x‖ ^ 2 := by
      funext x; rw [hodd, norm_neg]
    have i2 := ii_bdd hm2 hL.le (fun x hx => hb2 x ⟨by linarith [hx.1], hx.2⟩)
    rw [split_sym (ii_bdd hm2 (by linarith) (fun x hx => hb2 x ⟨hx.1, by linarith [hx.2]⟩))
      i2 (by rw [e0]; exact i2)]
    have e1 : ∀ x, ‖F x‖ ^ 2 + ‖F (-x)‖ ^ 2 = 2 * ‖F x‖ ^ 2 := fun x => by
      rw [hodd, norm_neg]; ring
    simp_rw [e1]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ (fun x hx => ?_))
    rw [uIoc_of_le hL.le] at hx
    simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.sign_of_pos hx.1,
      abs_of_pos hx.1, abs_one, one_mul, sq_abs]
  have := parseval_transfer hL F hFm C (fun x hx => hFb x (Ioc_subset_Icc_self hx)) S hcoef heven
    h0 _ hI
  convert this using 1
  funext m
  simp only [hS]
  push_cast
  field_simp

/-- Completeness of the cosine system on `[0, L]` for a mean-zero function (Parseval for the even
extension). -/
theorem cosine_parseval : Pilot.Leaf.MA.cosine_parseval := by
  intro L hL g hg hmean
  set F : ℝ → ℂ := fun x => ((g |x| : ℝ) : ℂ) with hF
  have hFc : Continuous F := Complex.continuous_ofReal.comp (hg.comp continuous_abs)
  have hFm : AEStronglyMeasurable F volume := hFc.aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hFc.continuousOn (s := Icc (-L) L))
  have heq : ∀ x, F (-x) = F x := fun x => by simp only [hF, abs_neg]
  set S : ℤ → ℝ := fun n => ∫ x in (0:ℝ)..L, g x * Real.cos (π * n * x / L) with hS
  have hii : ∀ n : ℤ, ∀ a b, -L ≤ a → a ≤ b → b ≤ L →
      IntervalIntegrable (fun x => F x * ex L n x) volume a b := fun n a b _ _ _ =>
    (hFc.mul (ex_cont L n)).intervalIntegrable _ _
  have hii' : ∀ n : ℤ, IntervalIntegrable (fun x => F (-x) * ex L n (-x)) volume 0 L := fun n =>
    ((hFc.comp continuous_neg).mul ((ex_cont L n).comp continuous_neg)).intervalIntegrable _ _
  have hcoef : ∀ n, ‖fourierCoeffOn (by linarith : -L < L) F n‖ = |S n| / L := by
    intro n
    rw [coeff_sym L hL F n, split_sym (hii n (-L) 0 le_rfl (by linarith) (by linarith))
      (hii n 0 L (by linarith) hL.le le_rfl) (hii' n)]
    have e : ∫ x in (0:ℝ)..L, (F x * ex L n x + F (-x) * ex L n (-x)) =
        2 * ((S n : ℝ) : ℂ) := by
      have e1 : ∀ x ∈ uIcc (0:ℝ) L, F x * ex L n x + F (-x) * ex L n (-x) =
          2 * ((g x * Real.cos (π * n * x / L) : ℝ) : ℂ) := by
        intro x hx
        rw [uIcc_of_le hL.le] at hx
        rw [heq, ← mul_add, ex_add]
        simp only [hF, abs_of_nonneg hx.1]; push_cast; ring
      rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal]
    rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * L))]
    norm_num
    field_simp
  have heven : ∀ n : ℤ, |S (-n)| = |S n| := by
    intro n
    have : S (-n) = S n := by
      simp only [hS]
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      simp only [Int.cast_neg]
      rw [show π * -(n:ℝ) * x / L = -(π * n * x / L) by ring, Real.cos_neg]
    rw [this]
  have h0 : S 0 = 0 := by simpa [hS] using hmean
  have hI : ∫ x in (-L)..L, ‖F x‖ ^ 2 = 2 * ∫ x in (0:ℝ)..L, g x ^ 2 := by
    have hc2 : Continuous (fun x => ‖F x‖ ^ 2) := by fun_prop
    rw [split_sym (hc2.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
      ((hc2.comp continuous_neg).intervalIntegrable _ _)]
    have e1 : ∀ x, ‖F x‖ ^ 2 + ‖F (-x)‖ ^ 2 = 2 * ‖F x‖ ^ 2 := fun x => by rw [heq]; ring
    simp_rw [e1]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le hL.le] at hx
    simp only [hF, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1, sq_abs]
  have := parseval_transfer hL F hFm C (fun x hx => hC x (Ioc_subset_Icc_self hx)) S hcoef heven
    h0 _ hI
  convert this using 1
  funext m
  simp only [hS]
  push_cast
  field_simp

end Pilot.Proof.MA
