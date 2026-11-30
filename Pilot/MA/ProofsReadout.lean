import Mathlib
import Patterns.Analysis.Spectra
import Pilot.MA.Shared
import Pilot.MA.Leaves

/-!
# Pilot.MA.ProofsReadout: the interchange of the modal double series with the clock average

Mathematics only.  (i) The closed form of the cosine moment coefficient
`c_{nm} = (L/4)([m = n + 2k] + [n = m + 2k] − [n + m = 2k])`, so each inner series has at most
three terms; (ii) a bound uniform in the clock reading, summable by the energy hypothesis;
(iii) dominated convergence for the interval integral.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open Pilot.MA.Shared Patterns.Analysis.Spectra

namespace Pilot.MA.AuxR

lemma prod_to_sum (a b c : ℝ) :
    Real.cos a * (Real.sin b * Real.sin c) =
      (Real.cos (a - b + c) + Real.cos (a + b - c) - Real.cos (a - b - c) - Real.cos (a + b + c)) / 4 := by
  simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  ring_nf

lemma int_cos_j (L : ℝ) (hL : 0 < L) (j : ℤ) :
    ∫ ξ in (0:ℝ)..L, Real.cos ((j:ℝ) * (π / L * ξ)) = if j = 0 then L else 0 := by
  have := integral_rescale hL (fun x => Real.cos ((j:ℝ) * x))
  rw [this, Patterns.Analysis.Spectra.integral_cos_int_pi]
  split_ifs
  · field_simp
  · simp

/-- The closed form of the cosine moment coefficient. -/
lemma cmom_eq {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) (n m : ℕ) :
    cmom L k n m = L / 4 * ((if m = n + 2 * k then 1 else 0) + (if n = m + 2 * k then 1 else 0) -
      (if n + m = 2 * k then 1 else 0)) := by
  set j1 : ℤ := 2 * k - n + m
  set j2 : ℤ := 2 * k + n - m
  set j3 : ℤ := 2 * k - n - m
  set j4 : ℤ := 2 * k + n + m
  have hpt : ∀ ξ : ℝ, Real.cos (2 * k * π * ξ / L) *
      (Real.sin (n * π / L * ξ) * Real.sin (m * π / L * ξ)) =
      (Real.cos ((j1:ℝ) * (π / L * ξ)) + Real.cos ((j2:ℝ) * (π / L * ξ)) -
        Real.cos ((j3:ℝ) * (π / L * ξ)) - Real.cos ((j4:ℝ) * (π / L * ξ))) / 4 := by
    intro ξ
    rw [prod_to_sum]
    simp only [j1, j2, j3, j4]
    push_cast
    ring_nf
  have hc : ∀ j : ℤ, Continuous (fun ξ : ℝ => Real.cos ((j:ℝ) * (π / L * ξ))) := fun j => by
    fun_prop
  unfold cmom
  simp_rw [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_add, int_cos_j L hL, int_cos_j L hL, int_cos_j L hL, int_cos_j L hL]
  · have e1 : (j1 = 0) ↔ (n = m + 2 * k) := by simp only [j1]; omega
    have e2 : (j2 = 0) ↔ (m = n + 2 * k) := by simp only [j2]; omega
    have e3 : (j3 = 0) ↔ (n + m = 2 * k) := by simp only [j3]; omega
    have e4 : ¬ (j4 = 0) := by simp only [j4]; omega
    simp only [e1, e2, e3, e4, ↓reduceIte]
    split_ifs <;> ring
  all_goals first
    | exact (hc _).intervalIntegrable _ _
    | exact ((hc _).add (hc _)).intervalIntegrable _ _
    | exact (((hc _).add (hc _)).sub (hc _)).intervalIntegrable _ _

/-- The two indicator coefficients of the inner series. -/
noncomputable def ι1 (k n : ℕ) : ℝ := if 2 * k ≤ n then 1 else 0
noncomputable def ι2 (k n : ℕ) : ℝ := if n ≤ 2 * k then 1 else 0

lemma tsum_single_ite {f : ℕ → ℝ} (b : ℕ) (h : ∀ m, m ≠ b → f m = 0) :
    Summable f ∧ ∑' m, f m = f b :=
  ⟨(hasSum_single b h).summable, tsum_eq_single b h⟩

/-- Each inner series has at most three terms. -/
lemma inner_eq {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) (n : ℕ) (c : ℕ → ℝ) :
    ∑' m : ℕ, cmom L k n m * c m =
      L / 4 * (c (n + 2 * k) + ι1 k n * c (n - 2 * k) - ι2 k n * c (2 * k - n)) := by
  have e : ∀ m, cmom L k n m * c m = L / 4 * ((if m = n + 2 * k then c m else 0) +
      (if n = m + 2 * k then c m else 0) - (if n + m = 2 * k then c m else 0)) := fun m => by
    rw [cmom_eq hL hk]; split_ifs <;> ring
  simp_rw [e]
  obtain ⟨s1, t1⟩ := tsum_single_ite (f := fun m => if m = n + 2 * k then c m else 0) (n + 2 * k)
    (fun m hm => by simp [hm])
  obtain ⟨s2, t2⟩ := tsum_single_ite (f := fun m => if n = m + 2 * k then c m else 0) (n - 2 * k)
    (fun m hm => by
      have : n ≠ m + 2 * k := fun h => hm (by omega)
      simp [this])
  obtain ⟨s3, t3⟩ := tsum_single_ite (f := fun m => if n + m = 2 * k then c m else 0) (2 * k - n)
    (fun m hm => by
      have : n + m ≠ 2 * k := fun h => hm (by omega)
      simp [this])
  rw [tsum_mul_left, (s1.add s2).tsum_sub s3, s1.tsum_add s2, t1, t2, t3]
  have hA : (if n = n - 2 * k + 2 * k then c (n - 2 * k) else 0) = ι1 k n * c (n - 2 * k) := by
    unfold ι1
    by_cases h : 2 * k ≤ n
    · simp only [eq_true (by omega : n = n - 2 * k + 2 * k), eq_true h, ↓reduceIte, one_mul]
    · simp only [eq_false (by omega : ¬ n = n - 2 * k + 2 * k), eq_false h, ↓reduceIte, zero_mul]
  have hB : (if n + (2 * k - n) = 2 * k then c (2 * k - n) else 0) = ι2 k n * c (2 * k - n) := by
    unfold ι2
    by_cases h : n ≤ 2 * k
    · simp only [eq_true (by omega : n + (2 * k - n) = 2 * k), eq_true h, ↓reduceIte, one_mul]
    · simp only [eq_false (by omega : ¬ n + (2 * k - n) = 2 * k), eq_false h, ↓reduceIte, zero_mul]
  rw [hA, hB]
  simp only [↓reduceIte]

lemma ι1_bound (k n : ℕ) : 0 ≤ ι1 k n ∧ ι1 k n ≤ 1 := by unfold ι1; split_ifs <;> norm_num
lemma ι2_bound (k n : ℕ) : 0 ≤ ι2 k n ∧ ι2 k n ≤ 1 := by unfold ι2; split_ifs <;> norm_num

/-- The amplitude bound `|a_n| + |d_n|`. -/
noncomputable def A (a d : ℕ → ℝ) (n : ℕ) : ℝ := |a n| + |d n|

lemma A_nonneg (a d : ℕ → ℝ) (n : ℕ) : 0 ≤ A a d n := by unfold A; positivity

lemma Xc_bound (a d : ℕ → ℝ) (v L : ℝ) (n : ℕ) (τ : ℝ) : |Xc a d v L n τ| ≤ A a d n := by
  unfold Xc A
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := Real.abs_cos_le_one (om v L n * τ)
  have h2 := Real.abs_sin_le_one (om v L n * τ)
  have := abs_nonneg (a n); have := abs_nonneg (d n)
  nlinarith

lemma Vc_bound (a d : ℕ → ℝ) (v L : ℝ) (n : ℕ) (τ : ℝ) :
    |Vc a d v L n τ| ≤ |om v L n| * A a d n := by
  unfold Vc A
  rw [abs_mul]
  gcongr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg]
  have h1 := Real.abs_cos_le_one (om v L n * τ)
  have h2 := Real.abs_sin_le_one (om v L n * τ)
  have := abs_nonneg (a n); have := abs_nonneg (d n)
  nlinarith

/-- The pair bound `P n m ≥ |ε(X_n, Ẋ_m)|`, uniform in the clock reading. -/
noncomputable def P (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L : ℝ) (n m : ℕ) : ℝ :=
  A a₁ d₁ n * (|om v L m| * A a₂ d₂ m) + A a₂ d₂ n * (|om v L m| * A a₁ d₁ m)

lemma cross_bound (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L : ℝ) (n m : ℕ) (τ : ℝ) :
    |cross a₁ a₂ d₁ d₂ v L n m τ| ≤ P a₁ a₂ d₁ d₂ v L n m := by
  unfold cross P
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (Xc_bound _ _ _ _ _ _) (Vc_bound _ _ _ _ _ _) (abs_nonneg _)
      (A_nonneg _ _ _))
    (mul_le_mul (Xc_bound _ _ _ _ _ _) (Vc_bound _ _ _ _ _ _) (abs_nonneg _) (A_nonneg _ _ _))

lemma P_nonneg (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L : ℝ) (n m : ℕ) : 0 ≤ P a₁ a₂ d₁ d₂ v L n m := by
  unfold P
  have := A_nonneg a₁ d₁ n; have := A_nonneg a₂ d₂ n
  have := A_nonneg a₁ d₁ m; have := A_nonneg a₂ d₂ m
  positivity

/-- The inner series as a function of the clock reading. -/
noncomputable def Gn (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L : ℝ) (k n : ℕ) (τ : ℝ) : ℝ :=
  L / 4 * (cross a₁ a₂ d₁ d₂ v L n (n + 2 * k) τ + ι1 k n * cross a₁ a₂ d₁ d₂ v L n (n - 2 * k) τ -
    ι2 k n * cross a₁ a₂ d₁ d₂ v L n (2 * k - n) τ)

/-- Its bound, uniform in the clock reading. -/
noncomputable def β (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L : ℝ) (k n : ℕ) : ℝ :=
  L / 4 * (P a₁ a₂ d₁ d₂ v L n (n + 2 * k) + P a₁ a₂ d₁ d₂ v L n (n - 2 * k) +
    P a₁ a₂ d₁ d₂ v L n (2 * k - n))

lemma Gn_bound {L : ℝ} (hL : 0 < L) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v : ℝ) (k n : ℕ) (τ : ℝ) :
    ‖Gn a₁ a₂ d₁ d₂ v L k n τ‖ ≤ β a₁ a₂ d₁ d₂ v L k n := by
  unfold Gn β
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < L / 4)]
  gcongr
  obtain ⟨i1, i1'⟩ := ι1_bound k n
  obtain ⟨i2, i2'⟩ := ι2_bound k n
  have c1 := cross_bound a₁ a₂ d₁ d₂ v L n (n + 2 * k) τ
  have c2 := cross_bound a₁ a₂ d₁ d₂ v L n (n - 2 * k) τ
  have c3 := cross_bound a₁ a₂ d₁ d₂ v L n (2 * k - n) τ
  have p2 := P_nonneg a₁ a₂ d₁ d₂ v L n (n - 2 * k)
  have p3 := P_nonneg a₁ a₂ d₁ d₂ v L n (2 * k - n)
  have e2 : |ι1 k n * cross a₁ a₂ d₁ d₂ v L n (n - 2 * k) τ| ≤ P a₁ a₂ d₁ d₂ v L n (n - 2 * k) := by
    rw [abs_mul, abs_of_nonneg i1]
    exact (mul_le_of_le_one_left (abs_nonneg _) i1').trans c2
  have e3 : |ι2 k n * cross a₁ a₂ d₁ d₂ v L n (2 * k - n) τ| ≤ P a₁ a₂ d₁ d₂ v L n (2 * k - n) := by
    rw [abs_mul, abs_of_nonneg i2]
    exact (mul_le_of_le_one_left (abs_nonneg _) i2').trans c3
  have b1 := abs_le.1 c1
  have b2 := abs_le.1 e2
  have b3 := abs_le.1 e3
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- Summability of the uniform bound from the energy hypothesis. -/
lemma β_summable {L v : ℝ} (hL : 0 < L) (hv : 0 < v) (a₁ a₂ d₁ d₂ : ℕ → ℝ)
    (hH : Summable (fun n : ℕ => ((n:ℝ) * π * v / L) ^ 2 *
      (a₁ n ^ 2 + a₂ n ^ 2 + d₁ n ^ 2 + d₂ n ^ 2))) (k : ℕ) :
    Summable (β a₁ a₂ d₁ d₂ v L k) := by
  set H := fun n : ℕ => ((n:ℝ) * π * v / L) ^ 2 * (a₁ n ^ 2 + a₂ n ^ 2 + d₁ n ^ 2 + d₂ n ^ 2) with hHd
  have hH0 : ∀ n, 0 ≤ H n := fun n => by positivity
  have hom1 : 0 < om v L 1 := by unfold om; positivity
  have homn : ∀ n : ℕ, om v L n = n * om v L 1 := fun n => by unfold om; ring
  have hA2 : ∀ (a d : ℕ → ℝ) n, A a d n ^ 2 ≤ 2 * (a n ^ 2 + d n ^ 2) := fun a d n => by
    unfold A
    have := sq_abs (a n); have := sq_abs (d n)
    nlinarith [sq_nonneg (|a n| - |d n|)]
  -- `W` part: `(|ω_m| A_m)²`
  have hW : ∀ (a d : ℕ → ℝ), (∀ m, a m ^ 2 + d m ^ 2 ≤ a₁ m ^ 2 + a₂ m ^ 2 + d₁ m ^ 2 + d₂ m ^ 2) →
      Summable (fun m => (|om v L m| * A a d m) ^ 2) := fun a d had => by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (hH.mul_left 2)
    rw [mul_pow, sq_abs]
    have h1 := hA2 a d m
    have h2 := had m
    have h3 : 0 ≤ om v L m ^ 2 := sq_nonneg _
    simp only [hHd]
    calc om v L m ^ 2 * A a d m ^ 2 ≤ om v L m ^ 2 * (2 * (a m ^ 2 + d m ^ 2)) := by gcongr
      _ ≤ om v L m ^ 2 * (2 * (a₁ m ^ 2 + a₂ m ^ 2 + d₁ m ^ 2 + d₂ m ^ 2)) := by gcongr
      _ = 2 * (((m:ℝ) * π * v / L) ^ 2 * (a₁ m ^ 2 + a₂ m ^ 2 + d₁ m ^ 2 + d₂ m ^ 2)) := by
          unfold om; ring
  -- `Q` part: `A_n²`
  have hQ : ∀ (a d : ℕ → ℝ), (∀ m, a m ^ 2 + d m ^ 2 ≤ a₁ m ^ 2 + a₂ m ^ 2 + d₁ m ^ 2 + d₂ m ^ 2) →
      Summable (fun n => A a d n ^ 2) := fun a d had => by
    refine (summable_nat_add_iff 1).1 ?_
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (((summable_nat_add_iff 1).2 hH).mul_left (2 / om v L 1 ^ 2))
    have h1 := hA2 a d (n + 1)
    have h2 := had (n + 1)
    have hn : (1:ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have e : ((((n + 1 : ℕ) : ℝ)) * π * v / L) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 * om v L 1 ^ 2 := by
      unfold om; push_cast; ring
    simp only [hHd]
    rw [e]
    have hq0 : 0 ≤ a₁ (n + 1) ^ 2 + a₂ (n + 1) ^ 2 + d₁ (n + 1) ^ 2 + d₂ (n + 1) ^ 2 := by
      positivity
    have hom2 : 0 < om v L 1 ^ 2 := by positivity
    rw [show 2 / om v L 1 ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * om v L 1 ^ 2 *
        (a₁ (n + 1) ^ 2 + a₂ (n + 1) ^ 2 + d₁ (n + 1) ^ 2 + d₂ (n + 1) ^ 2)) =
        2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (a₁ (n + 1) ^ 2 + a₂ (n + 1) ^ 2 + d₁ (n + 1) ^ 2 +
          d₂ (n + 1) ^ 2) by field_simp]
    nlinarith
  have had1 : ∀ m, a₁ m ^ 2 + d₁ m ^ 2 ≤ a₁ m ^ 2 + a₂ m ^ 2 + d₁ m ^ 2 + d₂ m ^ 2 := fun m => by
    nlinarith [sq_nonneg (a₂ m), sq_nonneg (d₂ m)]
  have had2 : ∀ m, a₂ m ^ 2 + d₂ m ^ 2 ≤ a₁ m ^ 2 + a₂ m ^ 2 + d₁ m ^ 2 + d₂ m ^ 2 := fun m => by
    nlinarith [sq_nonneg (a₁ m), sq_nonneg (d₁ m)]
  have hW1 := hW a₁ d₁ had1
  have hW2 := hW a₂ d₂ had2
  have hQ1 := hQ a₁ d₁ had1
  have hQ2 := hQ a₂ d₂ had2
  -- the three index maps
  have hW0 : ∀ (a d : ℕ → ℝ), (|om v L 0| * A a d 0) ^ 2 = 0 := fun a d => by simp [om]
  have shift : ∀ {w : ℕ → ℝ}, Summable w → (∀ n, 0 ≤ w n) → w 0 = 0 →
      Summable (fun n => w (n + 2 * k)) ∧ Summable (fun n => w (n - 2 * k)) ∧
        Summable (fun n => w (2 * k - n)) := fun {w} hw hw0 hw00 => by
    refine ⟨(summable_nat_add_iff (2 * k)).2 hw, (summable_nat_add_iff (2 * k)).1 ?_, ?_⟩
    · simpa using hw
    · refine summable_of_ne_finset_zero (s := Finset.range (2 * k)) (fun n hn => ?_)
      rw [Finset.mem_range, not_lt] at hn
      rw [show 2 * k - n = 0 by omega, hw00]
  obtain ⟨s1a, s1b, s1c⟩ := shift hW1 (fun _ => sq_nonneg _) (hW0 a₁ d₁)
  obtain ⟨s2a, s2b, s2c⟩ := shift hW2 (fun _ => sq_nonneg _) (hW0 a₂ d₂)
  -- the AM-GM bound of `P`
  have hP : ∀ n m, P a₁ a₂ d₁ d₂ v L n m ≤ (A a₁ d₁ n ^ 2 + (|om v L m| * A a₂ d₂ m) ^ 2 +
      A a₂ d₂ n ^ 2 + (|om v L m| * A a₁ d₁ m) ^ 2) / 2 := fun n m => by
    unfold P
    nlinarith [sq_nonneg (A a₁ d₁ n - |om v L m| * A a₂ d₂ m),
      sq_nonneg (A a₂ d₂ n - |om v L m| * A a₁ d₁ m)]
  have hsumQ := hQ1.add hQ2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (((((hsumQ.add (s2a.add s1a)).add (hsumQ.add (s2b.add s1b))).add
      (hsumQ.add (s2c.add s1c))).div_const 2).mul_left (L / 4))
  · unfold β
    have := P_nonneg a₁ a₂ d₁ d₂ v L n (n + 2 * k)
    have := P_nonneg a₁ a₂ d₁ d₂ v L n (n - 2 * k)
    have := P_nonneg a₁ a₂ d₁ d₂ v L n (2 * k - n)
    positivity
  · unfold β
    have e1 := hP n (n + 2 * k)
    have e2 := hP n (n - 2 * k)
    have e3 := hP n (2 * k - n)
    have hL4 : (0:ℝ) ≤ L / 4 := by positivity
    nlinarith

lemma Gn_cont (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L : ℝ) (k n : ℕ) : Continuous (Gn a₁ a₂ d₁ d₂ v L k n) := by
  unfold Gn
  exact continuous_const.mul (((cont_cross _ _ _ _ _ _ _ _).add
    (continuous_const.mul (cont_cross _ _ _ _ _ _ _ _))).sub
    (continuous_const.mul (cont_cross _ _ _ _ _ _ _ _)))

/-- The period average is linear on the three-term combination. -/
lemma periodAverage_Gn (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L : ℝ) (k n : ℕ) :
    periodAverage v L (Gn a₁ a₂ d₁ d₂ v L k n) =
      L / 4 * (periodAverage v L (cross a₁ a₂ d₁ d₂ v L n (n + 2 * k)) +
        ι1 k n * periodAverage v L (cross a₁ a₂ d₁ d₂ v L n (n - 2 * k)) -
        ι2 k n * periodAverage v L (cross a₁ a₂ d₁ d₂ v L n (2 * k - n))) := by
  unfold periodAverage Gn
  have c := fun m => cont_cross a₁ a₂ d₁ d₂ v L n m
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · ring
  all_goals first
    | exact ((c _).add (continuous_const.mul (c _))).intervalIntegrable _ _
    | exact (continuous_const.mul (c _)).intervalIntegrable _ _
    | exact (c _).intervalIntegrable _ _

end Pilot.MA.AuxR

namespace Pilot.Proof.MA

open Pilot.MA.AuxR

/-- The interchange of the modal double series with the clock average on finite-energy data. -/
theorem readout_interchange : Pilot.Leaf.MA.readout_interchange := by
  intro α v L hL hv a₁ a₂ d₁ d₂ hH k hk
  have hin : ∀ n τ, ∑' m : ℕ, cmom L k n m * cross a₁ a₂ d₁ d₂ v L n m τ =
      Gn a₁ a₂ d₁ d₂ v L k n τ := fun n τ => inner_eq hL hk n _
  have hin2 : ∀ n, ∑' m : ℕ, cmom L k n m * periodAverage v L (cross a₁ a₂ d₁ d₂ v L n m) =
      periodAverage v L (Gn a₁ a₂ d₁ d₂ v L k n) := fun n => by
    rw [inner_eq hL hk n, periodAverage_Gn]
  simp_rw [hin, hin2]
  have hsβ := β_summable hL hv a₁ a₂ d₁ d₂ hH k
  have hGs : ∀ τ, Summable (fun n => Gn a₁ a₂ d₁ d₂ v L k n τ) := fun τ =>
    Summable.of_norm_bounded hsβ (fun n => Gn_bound hL _ _ _ _ v k n τ)
  have hDC := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := 2 * π / om v L 1)
    (F := fun n τ => Gn a₁ a₂ d₁ d₂ v L k n τ) (f := fun τ => ∑' n, Gn a₁ a₂ d₁ d₂ v L k n τ)
    (fun n _ => β a₁ a₂ d₁ d₂ v L k n)
    (fun n => (Gn_cont a₁ a₂ d₁ d₂ v L k n).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun τ _ => Gn_bound hL _ _ _ _ v k n τ))
    (ae_of_all _ (fun _ _ => hsβ))
    intervalIntegrable_const
    (ae_of_all _ (fun τ _ => (hGs τ).hasSum))
  unfold periodAverage
  rw [intervalIntegral.integral_const_mul, ← hDC.tsum_eq, tsum_mul_left]
  ring

end Pilot.Proof.MA
