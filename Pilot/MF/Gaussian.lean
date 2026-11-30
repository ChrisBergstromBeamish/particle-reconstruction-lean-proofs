import Mathlib
import Patterns.Finite.Targets

/-!
# Pilot.MF.Gaussian: `gaussian_expectations_goal` (decomposition pilot, track MF)

`V.G`, `G.WIDTH`, G711-730 of `work/III-pat-gc.md` (A.85): "The values `10.8, 1.5, 0.09` are expectations under
the separate Gaussian comparison" (contract B4 `V.G, G.WIDTH` row), `34·P(|Z| > k)` for `k = 1, 2, 3`, printed at
G730 ("exact-value expectation 10.8 1.5 0.09"). Plain mathematics (kind M): certified enclosures of the standard
Gaussian tail `1 - Φ(k)`, with `Φ` the `cdf` of mathlib's `gaussianReal 0 1`.

Method. `1 - Φ(k) = 1/2 - (2π)^{-1/2} ∫₀ᵏ e^{-x²/2} dx` (from `integral_gaussian_Ioi` and the total mass one);
the integrand lies between the partial sums of `e^{-t}` at `t = x²/2` of odd and even order (an alternating
bound proved here for every order by monotonicity), whose integrals are explicit rationals; `π` is bracketed by
mathlib's `Real.pi_gt_d20`, `Real.pi_lt_d20`. The comparison itself (the "separate Gaussian comparison", a model
of the scatter, `COMP`) is not asserted: the theorem is the arithmetic of the three printed expectations.
-/

namespace Pilot.MF.Gauss

open Real MeasureTheory ProbabilityTheory Set intervalIntegral

/-- The partial sums `P n t = Σ_{i ≤ n} (-t)^i / i!` of `e^{-t}`. -/
noncomputable def P : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t => P n t + (-t) ^ (n + 1) / ((n + 1).factorial : ℝ)

theorem P_succ (n : ℕ) : P (n + 1) = fun t => P n t + (-t) ^ (n + 1) / ((n + 1).factorial : ℝ) := rfl

theorem P_at_zero (n : ℕ) : P n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [P_succ, ih]

theorem P_continuous (n : ℕ) : Continuous (P n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => rw [P_succ]; exact ih.add ((continuous_neg.pow _).div_const _)

theorem term_deriv (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (-x) ^ (m + 1) / ((m + 1).factorial : ℝ)) (-((-t) ^ m / (m.factorial : ℝ))) t := by
  have h := ((hasDerivAt_neg t).pow (m + 1)).div_const ((m + 1).factorial : ℝ)
  convert h using 1
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem P_deriv (n : ℕ) (t : ℝ) : HasDerivAt (P (n + 1)) (-(P n t)) t := by
  induction n generalizing t with
  | zero =>
    rw [P_succ]
    have h := (hasDerivAt_const t (1 : ℝ)).add (term_deriv 0 t)
    convert h using 1
    · funext x; simp [P]
    · simp [P]
  | succ n ih =>
    rw [P_succ (n + 1)]
    have h := (ih t).add (term_deriv (n + 1) t)
    convert h using 1
    rw [P_succ]
    ring

/-- The alternating bound: `(-1)^(n+1) (e^{-t} - P n t) ≥ 0` for every `t ≥ 0` and every order `n`. -/
theorem alternating (n : ℕ) : ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1) ^ (n + 1) * (Real.exp (-t) - P n t) := by
  induction n with
  | zero =>
    intro t ht
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp [P]
    linarith
  | succ n ih =>
    intro t ht
    set g : ℝ → ℝ := fun x => (-1) ^ (n + 1 + 1) * (Real.exp (-x) - P (n + 1) x) with hg
    have hd : ∀ x, HasDerivAt g ((-1) ^ (n + 1) * (Real.exp (-x) - P n x)) x := by
      intro x
      have h := (((hasDerivAt_neg x).exp).sub (P_deriv n x)).const_mul ((-1 : ℝ) ^ (n + 1 + 1))
      convert h using 1
      rw [pow_succ]
      ring
    have hmono : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      exact ih x (le_of_lt hx)
    have h0 : g 0 = 0 := by simp [hg, P_at_zero]
    have := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
    rw [h0] at this
    exact this

theorem exp_ge (m : ℕ) (t : ℝ) (ht : 0 ≤ t) : P (2 * m + 1) t ≤ Real.exp (-t) := by
  have h := alternating (2 * m + 1) t ht
  have e : ((-1 : ℝ) ^ (2 * m + 1 + 1)) = 1 := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num
  rw [e, one_mul] at h
  linarith

theorem exp_le (m : ℕ) (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ P (2 * m) t := by
  have h := alternating (2 * m) t ht
  have e : ((-1 : ℝ) ^ (2 * m + 1)) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [e] at h
  linarith

/-- The integrals of the partial sums at `t = x²/2`: `Σ_{i ≤ n} (-1/2)^i / i! · k^{2i+1} / (2i+1)`. -/
noncomputable def Qr : ℕ → ℝ → ℝ
  | 0, k => k
  | n + 1, k => Qr n k + (-1/2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) * (k ^ (2 * (n + 1) + 1) / (2 * (n + 1) + 1))

theorem integral_term (m : ℕ) (k : ℝ) :
    ∫ x in (0 : ℝ)..k, (-(x ^ 2 / 2)) ^ m / (m.factorial : ℝ) =
      (-1/2 : ℝ) ^ m / (m.factorial : ℝ) * (k ^ (2 * m + 1) / (2 * m + 1)) := by
  have e : ∀ x : ℝ, (-(x ^ 2 / 2)) ^ m / (m.factorial : ℝ) = (-1/2 : ℝ) ^ m / (m.factorial : ℝ) * x ^ (2 * m) := by
    intro x
    rw [show -(x ^ 2 / 2) = (-1/2 : ℝ) * x ^ 2 by ring, mul_pow, ← pow_mul]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  ring

theorem integral_P (n : ℕ) (k : ℝ) : ∫ x in (0 : ℝ)..k, P n (x ^ 2 / 2) = Qr n k := by
  induction n with
  | zero => simp [P, Qr]
  | succ n ih =>
    simp only [P_succ]
    have hPc : Continuous fun x : ℝ => P n (x ^ 2 / 2) :=
      (P_continuous n).comp (by fun_prop : Continuous fun x : ℝ => x ^ 2 / 2)
    have hT : Continuous fun x : ℝ => (-(x ^ 2 / 2)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by fun_prop
    rw [intervalIntegral.integral_add (hPc.intervalIntegrable 0 k) (hT.intervalIntegrable 0 k), ih, integral_term]
    simp only [Qr]
    push_cast
    ring

/-- `∫₀ᵏ e^{-x²/2}` lies between the integrals of the partial sums of orders `2m+1` and `2m`. -/
theorem integral_bounds (m : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    Qr (2 * m + 1) k ≤ ∫ x in (0 : ℝ)..k, Real.exp (-(x ^ 2 / 2)) ∧
    ∫ x in (0 : ℝ)..k, Real.exp (-(x ^ 2 / 2)) ≤ Qr (2 * m) k := by
  have hc : Continuous fun x : ℝ => Real.exp (-(x ^ 2 / 2)) := by fun_prop
  have hP : ∀ n, Continuous fun x : ℝ => P n (x ^ 2 / 2) := fun n =>
    (P_continuous n).comp (by fun_prop : Continuous fun x : ℝ => x ^ 2 / 2)
  constructor
  · rw [← integral_P]
    exact intervalIntegral.integral_mono_on hk ((hP _).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      (fun x _ => exp_ge m _ (by positivity))
  · rw [← integral_P]
    exact intervalIntegral.integral_mono_on hk (hc.intervalIntegrable _ _) ((hP _).intervalIntegrable _ _)
      (fun x _ => exp_le m _ (by positivity))

/-- The standard Gaussian tail through the integral from `0`. -/
theorem tail_eq (k : ℝ) (hk : 0 ≤ k) :
    1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) k =
      1 / 2 - (Real.sqrt (2 * π))⁻¹ * ∫ x in (0 : ℝ)..k, Real.exp (-(x ^ 2 / 2)) := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have hpdf : ∀ x, gaussianPDFReal 0 1 x = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
    intro x
    rw [gaussianPDFReal_def]
    simp [neg_div]
  have hint : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  have hcdf : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) k =
      ∫ x in Iic k, gaussianPDFReal 0 1 x := by
    rw [cdf_eq_real, Measure.real_def, gaussianReal_apply_eq_integral 0 hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic (fun x _ => gaussianPDFReal_nonneg 0 1 x))]
  have htot := integral_add_compl (measurableSet_Iic (a := k)) hint
  rw [integral_gaussianPDFReal_eq_one 0 hv, compl_Iic] at htot
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := k)) measurableSet_Ioi
    hint.integrableOn hint.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi hk] at hsplit
  have hhalf : ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 1 x = 1 / 2 := by
    simp_rw [hpdf]
    rw [MeasureTheory.integral_const_mul]
    have := integral_gaussian_Ioi (1 / 2)
    simp only [neg_mul, one_div] at this
    have e : ∀ x : ℝ, 2⁻¹ * x ^ 2 = x ^ 2 / 2 := fun x => by ring
    simp_rw [e] at this
    rw [this]
    have hs : Real.sqrt (π / 2⁻¹) = Real.sqrt (2 * π) := by congr 1; ring
    rw [hs]
    have : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  have hpart : ∫ x in Ioc (0 : ℝ) k, gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * π))⁻¹ * ∫ x in (0 : ℝ)..k, Real.exp (-(x ^ 2 / 2)) := by
    rw [← intervalIntegral.integral_of_le hk]
    simp_rw [hpdf]
    rw [intervalIntegral.integral_const_mul]
  rw [hcdf]
  linarith

theorem sqrt_two_pi_bounds : (25066282 / 10 ^ 7 : ℝ) < Real.sqrt (2 * π) ∧ Real.sqrt (2 * π) < 25066283 / 10 ^ 7 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- From bounds `L ≤ I ≤ U` and `s₁ < S < s₂` to bounds of `1/2 - I/S`. -/
theorem tail_bounds {I S L U s₁ s₂ : ℝ} (hL : L ≤ I) (hU : I ≤ U) (hL0 : 0 ≤ L) (hs₁ : 0 < s₁)
    (h1 : s₁ < S) (h2 : S < s₂) :
    1 / 2 - U / s₁ ≤ 1 / 2 - S⁻¹ * I ∧ 1 / 2 - S⁻¹ * I ≤ 1 / 2 - L / s₂ := by
  have hS : 0 < S := lt_trans hs₁ h1
  have hI : 0 ≤ I := le_trans hL0 hL
  rw [← div_eq_inv_mul]
  constructor
  · have : I / S ≤ U / s₁ := by
      rw [div_le_div_iff₀ hS hs₁]; nlinarith
    linarith
  · have : L / s₂ ≤ I / S := by
      rw [div_le_div_iff₀ (by linarith) hS]; nlinarith
    linarith

theorem tail_enclosure (k : ℝ) (hk : 0 ≤ k) (hL0 : 0 ≤ Qr 17 k) :
    1 / 2 - Qr 16 k / (25066282 / 10 ^ 7) ≤ 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) k ∧
    1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) k ≤ 1 / 2 - Qr 17 k / (25066283 / 10 ^ 7) := by
  rw [tail_eq k hk]
  have hb := integral_bounds 8 k hk
  have hs := sqrt_two_pi_bounds
  exact tail_bounds hb.1 hb.2 hL0 (by norm_num) hs.1 hs.2

/-! ### The six rational evaluations (exact rational arithmetic by `norm_num`) -/

theorem Qr17_1 : (85562439 / 10 ^ 8 : ℝ) ≤ Qr 17 1 := by norm_num [Qr, Nat.factorial]
theorem Qr16_1 : Qr 16 1 ≤ (85562440 / 10 ^ 8 : ℝ) := by norm_num [Qr, Nat.factorial]
theorem Qr17_2 : (119628801 / 10 ^ 8 : ℝ) ≤ Qr 17 2 := by norm_num [Qr, Nat.factorial]
theorem Qr16_2 : Qr 16 2 ≤ (119628802 / 10 ^ 8 : ℝ) := by norm_num [Qr, Nat.factorial]
theorem Qr17_3 : (124992453 / 10 ^ 8 : ℝ) ≤ Qr 17 3 := by norm_num [Qr, Nat.factorial]
theorem Qr16_3 : Qr 16 3 ≤ (124995520 / 10 ^ 8 : ℝ) := by norm_num [Qr, Nat.factorial]

end Pilot.MF.Gauss

open Pilot.MF.Gauss in
/-- **Closure** of `gaussian_expectations_goal` (V.G, G.WIDTH, G711-730): with `Φ` the `cdf` of the standard
Gaussian of mathlib, `34·2(1-Φ(k))` lies within `0.05, 0.05, 0.005` of the printed `10.8, 1.5, 0.09` at
`k = 1, 2, 3` (its values are `10.7886, 1.5470, 0.0918` to four places). Mathematics only; no hypothesis. -/
theorem Pilot.Closed.gaussian_expectations_goal_closed : Patterns.Finite.Targets.gaussian_expectations_goal := by
  unfold Patterns.Finite.Targets.gaussian_expectations_goal
  dsimp only
  have e1 := tail_enclosure 1 (by norm_num) (by linarith [Qr17_1])
  have e2 := tail_enclosure 2 (by norm_num) (by linarith [Qr17_2])
  have e3 := tail_enclosure 3 (by norm_num) (by linarith [Qr17_3])
  have a1 := Qr17_1; have b1 := Qr16_1; have a2 := Qr17_2; have b2 := Qr16_2
  have a3 := Qr17_3; have b3 := Qr16_3
  have hs1 : (0 : ℝ) < 25066282 / 10 ^ 7 := by norm_num
  have hs2 : (0 : ℝ) < 25066283 / 10 ^ 7 := by norm_num
  have d1 : Qr 16 1 / (25066282 / 10 ^ 7) ≤ (85562440 / 10 ^ 8) / (25066282 / 10 ^ 7) :=
    div_le_div_of_nonneg_right b1 hs1.le
  have d2 : Qr 16 2 / (25066282 / 10 ^ 7) ≤ (119628802 / 10 ^ 8) / (25066282 / 10 ^ 7) :=
    div_le_div_of_nonneg_right b2 hs1.le
  have d3 : Qr 16 3 / (25066282 / 10 ^ 7) ≤ (124995520 / 10 ^ 8) / (25066282 / 10 ^ 7) :=
    div_le_div_of_nonneg_right b3 hs1.le
  have c1 : (85562439 / 10 ^ 8) / (25066283 / 10 ^ 7) ≤ Qr 17 1 / (25066283 / 10 ^ 7) :=
    div_le_div_of_nonneg_right a1 hs2.le
  have c2 : (119628801 / 10 ^ 8) / (25066283 / 10 ^ 7) ≤ Qr 17 2 / (25066283 / 10 ^ 7) :=
    div_le_div_of_nonneg_right a2 hs2.le
  have c3 : (124992453 / 10 ^ 8) / (25066283 / 10 ^ 7) ≤ Qr 17 3 / (25066283 / 10 ^ 7) :=
    div_le_div_of_nonneg_right a3 hs2.le
  norm_num at d1 d2 d3 c1 c2 c3
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

#print axioms Pilot.Closed.gaussian_expectations_goal_closed
