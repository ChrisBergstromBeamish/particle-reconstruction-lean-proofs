import Mathlib
import Pilot.MA.Shared
import Pilot.MA.Leaves

/-!
# Pilot.MA.Proofs: proofs of leaves of kind M (decomposition pilot, 29 November 2026)

Each `Pilot.Proof.MA.<leaf>` proves `Pilot.Leaf.MA.<leaf>` without hypotheses.  Helper lemmas are
in `Pilot.MA.Aux2` (mathematics only).
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open Pilot.MA.Shared

namespace Pilot.MA.Aux2

lemma inv_fact_third_anti {j k : ℕ} (h : k ≤ j) :
    1 / ((j / 3).factorial : ℝ) ≤ 1 / ((k / 3).factorial : ℝ) := by
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.factorial_le (Nat.div_le_div_right h)

/-- `(3m+3)(3m+4) ≤ 12·4^m`. -/
lemma poly_le_exp (m : ℕ) : ((3 * m + 3 : ℕ) : ℝ) * ((3 * m + 4 : ℕ) : ℝ) ≤ 12 * 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    push_cast at ih ⊢
    have h4 : (0:ℝ) ≤ 4 ^ m := by positivity
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    rw [pow_succ]
    nlinarith

end Pilot.MA.Aux2

namespace Pilot.Proof.MA

open Pilot.MA.Aux2

/-- The majorant `|b_k| ≤ 1/⌊k/3⌋!` of the G397 coefficients. -/
theorem stroke_majorant : Pilot.Leaf.MA.stroke_majorant := by
  intro b h0 h1 h2 hrec k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | 2 => rw [h2, h0]; norm_num [abs_div]
    | k + 3 =>
      rw [hrec k]
      have hk1 : |b (k + 1)| ≤ 1 / ((k / 3).factorial : ℝ) :=
        (ih (k + 1) (by omega)).trans (inv_fact_third_anti (by omega))
      have hk0 : |b k| ≤ 1 / ((k / 3).factorial : ℝ) := ih k (by omega)
      have hdiv : (k + 3) / 3 = k / 3 + 1 := by omega
      rw [hdiv, Nat.factorial_succ]
      push_cast
      set F : ℝ := ((k / 3).factorial : ℝ) with hF
      have hF0 : 0 < F := by positivity
      have hm : ((k / 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.div_le_self k 3
      have hm0 : (0:ℝ) ≤ ((k / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hden : 0 < ((k:ℝ) + 2) * ((k:ℝ) + 3) := by positivity
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
      have hnum : |-((5 / 4) * b (k + 1) + b k / 2)| ≤ 7 / 4 * (1 / F) := by
        rw [abs_neg]
        calc |(5 / 4) * b (k + 1) + b k / 2| ≤ (5 / 4) * |b (k + 1)| + |b k| / 2 := by
              refine (abs_add_le _ _).trans (le_of_eq ?_)
              rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5 / 4), abs_div, abs_two]
          _ ≤ (5 / 4) * (1 / F) + (1 / F) / 2 := by gcongr
          _ = 7 / 4 * (1 / F) := by ring
      refine hnum.trans ?_
      rw [show 1 / ((((k / 3 : ℕ) : ℝ) + 1) * F) * (((k:ℝ) + 2) * ((k:ℝ) + 3)) =
          (((k:ℝ) + 2) * ((k:ℝ) + 3)) / (((k / 3 : ℕ) : ℝ) + 1) * (1 / F) by
        field_simp]
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hq : 7 / 4 ≤ (((k:ℝ) + 2) * ((k:ℝ) + 3)) / (((k / 3 : ℕ) : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      exact mul_le_mul_of_nonneg_right hq (by positivity)

end Pilot.Proof.MA

namespace Pilot.MA.Aux2

/-- A nonnegative summable sequence stays summable when each term is repeated three times. -/
lemma div3_summable {h : ℕ → ℝ} (hs : Summable h) (h0 : ∀ m, 0 ≤ h m) :
    Summable (fun k : ℕ => h (k / 3)) := by
  have hprod : Summable (fun p : ℕ × Fin 3 => h p.1 * 1) :=
    Summable.mul_of_nonneg hs (hasSum_fintype (fun _ : Fin 3 => (1:ℝ))).summable
      (fun m => h0 m) (fun _ => zero_le_one)
  have := (Nat.divModEquiv 3).summable_iff.2 hprod
  refine this.congr (fun k => ?_)
  rw [Function.comp_apply, mul_one]
  rfl

/-- The termwise bound of the majorant series. -/
lemma maj_term {x y : ℝ} (hx : 0 ≤ x) (hy1 : 1 ≤ y) (hxy : x ≤ y) (k : ℕ) :
    ((k:ℝ) + 1) * ((k:ℝ) + 2) * x ^ k / ((k / 3).factorial : ℝ) ≤
      12 * y ^ 2 * ((4 * y ^ 3) ^ (k / 3) / ((k / 3).factorial : ℝ)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = k / 3 := ⟨_, rfl⟩
  rw [← hm]
  have hk : k ≤ 3 * m + 2 := by omega
  have hxk : x ^ k ≤ y ^ 2 * (y ^ 3) ^ m := by
    calc x ^ k ≤ y ^ k := pow_le_pow_left₀ hx hxy k
      _ ≤ y ^ (3 * m + 2) := pow_le_pow_right₀ hy1 hk
      _ = y ^ 2 * (y ^ 3) ^ m := by rw [← pow_mul]; ring
  have hpk : ((k:ℝ) + 1) * ((k:ℝ) + 2) ≤ ((3 * m + 3 : ℕ) : ℝ) * ((3 * m + 4 : ℕ) : ℝ) := by
    have : (k:ℝ) ≤ 3 * m + 2 := by exact_mod_cast hk
    push_cast
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hF : 0 < (m.factorial : ℝ) := by positivity
  have hp := poly_le_exp m
  have hy0 : 0 ≤ y := le_trans zero_le_one hy1
  have h1 : ((k:ℝ) + 1) * ((k:ℝ) + 2) * x ^ k ≤ (12 * 4 ^ m) * (y ^ 2 * (y ^ 3) ^ m) := by
    have hxk0 : 0 ≤ x ^ k := pow_nonneg hx k
    have hk12 : 0 ≤ ((k:ℝ) + 1) * ((k:ℝ) + 2) := by positivity
    calc ((k:ℝ) + 1) * ((k:ℝ) + 2) * x ^ k
        ≤ ((3 * m + 3 : ℕ) : ℝ) * ((3 * m + 4 : ℕ) : ℝ) * (y ^ 2 * (y ^ 3) ^ m) :=
          mul_le_mul hpk hxk hxk0 (by positivity)
      _ ≤ (12 * 4 ^ m) * (y ^ 2 * (y ^ 3) ^ m) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
  have e : 12 * y ^ 2 * ((4 * y ^ 3) ^ m / (m.factorial : ℝ)) =
      (12 * 4 ^ m) * (y ^ 2 * (y ^ 3) ^ m) / (m.factorial : ℝ) := by
    rw [mul_pow]; ring
  rw [e]
  exact div_le_div_of_nonneg_right h1 hF.le

end Pilot.MA.Aux2

namespace Pilot.Proof.MA

open Pilot.MA.Aux2

/-- `Σ_k (k+1)(k+2) x^k/⌊k/3⌋!` converges for every `x ≥ 0`. -/
theorem majorant_summable : Pilot.Leaf.MA.majorant_summable := by
  intro x hx
  have hy1 : (1:ℝ) ≤ max 1 x := le_max_left _ _
  have hxy : x ≤ max 1 x := le_max_right _ _
  have hhs : Summable (fun m : ℕ => 12 * (max 1 x) ^ 2 * ((4 * (max 1 x) ^ 3) ^ m /
      (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (4 * (max 1 x) ^ 3)).mul_left _
  have hcomp := div3_summable hhs (fun m => by
    have : (0:ℝ) ≤ max 1 x := le_trans zero_le_one hy1
    positivity)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => maj_term hx hy1 hxy k) hcomp
  have : (0:ℝ) ≤ x ^ k := pow_nonneg hx k
  positivity

/-- Termwise differentiation of an everywhere-convergent power series. -/
theorem power_series_deriv : Pilot.Leaf.MA.power_series_deriv := by
  intro c hc s
  set R : ℝ := |s| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hsR : s ∈ Metric.ball (0:ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  -- the summable bound `n |c n| R^(n-1)`
  have hu : Summable (fun n : ℕ => (n:ℝ) * |c n| * R ^ (n - 1)) := by
    refine (summable_nat_add_iff 1).1 ?_
    convert hc R hR0 using 1
    funext k; simp only [Nat.add_sub_cancel]; push_cast; ring
  have hbound : ∀ n : ℕ, ∀ y ∈ Metric.ball (0:ℝ) R,
      ‖c n * ((n:ℝ) * y ^ (n - 1))‖ ≤ (n:ℝ) * |c n| * R ^ (n - 1) := by
    intro n y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have : |y| ^ (n - 1) ≤ R ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg y) hy.le _
    have h0 : (0:ℝ) ≤ |c n| * (n:ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  have hg0 : Summable (fun n : ℕ => c n * (0:ℝ) ^ n) := by
    refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    have : n ≠ 0 := by simpa using hn
    simp [zero_pow this]
  have key := hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => (n:ℝ) * |c n| * R ^ (n - 1))
    (g := fun n y => c n * y ^ n) (g' := fun n y => c n * ((n:ℝ) * y ^ (n - 1)))
    (t := Metric.ball (0:ℝ) R) (y₀ := 0) hu Metric.isOpen_ball (convex_ball 0 R).isPreconnected
    (fun n y _ => by simpa using (hasDerivAt_pow n y).const_mul (c n)) hbound
    (Metric.mem_ball_self (by positivity)) hg0 hsR
  have hsum' : Summable (fun n : ℕ => c n * ((n:ℝ) * s ^ (n - 1))) :=
    Summable.of_norm_bounded hu (fun n => hbound n s hsR)
  convert key using 1
  rw [hsum'.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  congr 1; funext k; push_cast; ring

end Pilot.Proof.MA

namespace Pilot.MA.Aux2

/-- The three exact starting values, by kernel computation in `ℚ`. -/
lemma bq_start : |bq 30| ≤ 1 / 10 ^ 24 ∧ 8 * |bq 31| ≤ 1 / 10 ^ 24 ∧ 64 * |bq 32| ≤ 1 / 10 ^ 24 := by
  decide +kernel

/-- `|b_{30+j}| ≤ 10⁻²⁴ (1/8)^j` for every `j`. -/
lemma bq_geom (j : ℕ) : |((bq (30 + j) : ℚ) : ℝ)| ≤ 1 / 10 ^ 24 * (1 / 8) ^ j := by
  obtain ⟨s0, s1, s2⟩ := bq_start
  have c0 := (Rat.cast_le (K := ℝ)).2 s0
  have c1 := (Rat.cast_le (K := ℝ)).2 s1
  have c2 := (Rat.cast_le (K := ℝ)).2 s2
  push_cast at c0 c1 c2
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simpa using c0
    | 1 => norm_num at c1 ⊢; linarith
    | 2 => norm_num at c2 ⊢; linarith
    | j + 3 =>
      have hrec := (bR_hyps).2.2.2 (30 + j)
      rw [show 30 + (j + 3) = 30 + j + 3 by omega, hrec]
      have h1 := ih (j + 1) (by omega)
      have h0 := ih j (by omega)
      rw [show 30 + (j + 1) = 30 + j + 1 by omega] at h1
      set q : ℝ := (1 / 8) ^ j with hq
      have hq0 : 0 ≤ q := by positivity
      have hjj : (0:ℝ) ≤ j := Nat.cast_nonneg j
      have hden : 0 < (((30 + j : ℕ) : ℝ) + 2) * (((30 + j : ℕ) : ℝ) + 3) := by positivity
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_neg]
      have hnum : |(5 / 4) * ((bq (30 + j + 1) : ℚ) : ℝ) + ((bq (30 + j) : ℚ) : ℝ) / 2| ≤
          (5 / 4) * (1 / 10 ^ 24 * (1 / 8) ^ (j + 1)) + (1 / 10 ^ 24 * q) / 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5 / 4), abs_div, abs_two]
        gcongr
      refine hnum.trans ?_
      have e1 : (1 / 8 : ℝ) ^ (j + 1) = q * (1 / 8) := by rw [hq, pow_succ]
      have e3 : (1 / 8 : ℝ) ^ (j + 3) = q * (1 / 512) := by rw [hq, pow_add]; norm_num
      rw [e1, e3]
      push_cast
      have hB : 0 ≤ 1 / 10 ^ 24 * q := by positivity
      nlinarith [mul_nonneg hB hjj, mul_nonneg hB (mul_nonneg hjj hjj)]

lemma lin_le_pow (k : ℕ) : (k:ℝ) + 31 ≤ 31 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith

end Pilot.MA.Aux2

namespace Pilot.Proof.MA

open Pilot.MA.Aux2

/-- The two tails of the stroke series beyond order 30 are below `10⁻²⁰`. -/
theorem stroke_tail : Pilot.Leaf.MA.stroke_tail := by
  -- the displacement tail
  have hg0 : HasSum (fun k : ℕ => 1 / 10 ^ 24 * (1 / 8 : ℝ) ^ k) (1 / 10 ^ 24 * (1 - 1 / 8)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hb0 : ∀ k : ℕ, ‖((bq (k + 30) : ℚ) : ℝ)‖ ≤ 1 / 10 ^ 24 * (1 / 8 : ℝ) ^ k := fun k => by
    rw [Real.norm_eq_abs, show k + 30 = 30 + k by omega]; exact bq_geom k
  have hs0 : Summable (fun k : ℕ => ((bq (k + 30) : ℚ) : ℝ)) := Summable.of_norm_bounded hg0.summable hb0
  have hn0 : Summable (fun k : ℕ => ‖((bq (k + 30) : ℚ) : ℝ)‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) hb0 hg0.summable
  -- the momentum tail
  have hg1 : HasSum (fun k : ℕ => 31 / 8 / 10 ^ 24 * (1 / 4 : ℝ) ^ k) (31 / 8 / 10 ^ 24 * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hb1 : ∀ k : ℕ, ‖(((k + 30 : ℕ) : ℝ) + 1) * ((bq (k + 30 + 1) : ℚ) : ℝ)‖ ≤
      31 / 8 / 10 ^ 24 * (1 / 4 : ℝ) ^ k := fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), show k + 30 + 1 = 30 + (k + 1) by omega]
    have h := bq_geom (k + 1)
    have hl := lin_le_pow k
    have hpos : (0:ℝ) ≤ 1 / 10 ^ 24 * (1 / 8) ^ (k + 1) := by positivity
    calc (((k + 30 : ℕ) : ℝ) + 1) * |((bq (30 + (k + 1)) : ℚ) : ℝ)|
        ≤ (((k + 30 : ℕ) : ℝ) + 1) * (1 / 10 ^ 24 * (1 / 8) ^ (k + 1)) := by gcongr
      _ ≤ (31 * 2 ^ k) * (1 / 10 ^ 24 * (1 / 8) ^ (k + 1)) := by
          gcongr; push_cast; linarith
      _ = 31 / 8 / 10 ^ 24 * (1 / 4 : ℝ) ^ k := by
          rw [pow_succ, show (1 / 4 : ℝ) = 2 * (1 / 8) by norm_num, mul_pow]; ring
  have hs1 : Summable (fun k : ℕ => (((k + 30 : ℕ) : ℝ) + 1) * ((bq (k + 30 + 1) : ℚ) : ℝ)) :=
    Summable.of_norm_bounded hg1.summable hb1
  have hn1 : Summable (fun k : ℕ => ‖(((k + 30 : ℕ) : ℝ) + 1) * ((bq (k + 30 + 1) : ℚ) : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb1 hg1.summable
  refine ⟨_, _, hs0.hasSum, ?_, hs1.hasSum, ?_⟩
  · have h1 := norm_tsum_le_tsum_norm hn0
    have h2 := hasSum_le hb0 hn0.hasSum hg0
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (h2.trans ?_)
    norm_num
  · have h1 := norm_tsum_le_tsum_norm hn1
    have h2 := hasSum_le hb1 hn1.hasSum hg1
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (h2.trans ?_)
    norm_num

end Pilot.Proof.MA
