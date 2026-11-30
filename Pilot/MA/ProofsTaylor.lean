import Mathlib
import Pilot.MA.Leaves

/-!
# Pilot.MA.ProofsTaylor: the second-order Taylor bound on `ℝ³` (leaf `taylor3`)

Mathematics only.  The restriction to the segment `t ↦ X + tξ` reduces the bound to one variable,
where three applications of the mean value inequality give `M‖ξ‖³/6`.
-/

open Set Real

namespace Pilot.MA.AuxT

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- One-variable Taylor bound: if `g0' = g1`, `g1' = g2` and `|g2 t − g2 0| ≤ K t` on `[0, 1]`,
then `|g0 1 − g0 0 − g1 0 − g2 0/2| ≤ K/6`. -/
lemma taylor_1d {g0 g1 g2 : ℝ → ℝ} {K : ℝ} (h0 : ∀ t, HasDerivAt g0 (g1 t) t)
    (h1 : ∀ t, HasDerivAt g1 (g2 t) t) (h2 : ∀ t ∈ Icc (0:ℝ) 1, |g2 t - g2 0| ≤ K * t) :
    |g0 1 - g0 0 - g1 0 - g2 0 / 2| ≤ K / 6 := by
  -- first step: `|g1 t − g1 0 − t g2 0| ≤ K t²/2`
  have hr1d : ∀ t, HasDerivAt (fun t => g1 t - g1 0 - t * g2 0) (g2 t - g2 0) t := fun t => by
    have := ((h1 t).sub_const (g1 0)).sub ((hasDerivAt_id' t).mul_const (g2 0))
    convert this using 1
    ring
  have hB1 : ∀ t, HasDerivAt (fun t : ℝ => K * t ^ 2 / 2) (K * t) t := fun t => by
    have := ((hasDerivAt_pow 2 t).const_mul K).div_const 2
    convert this using 1; push_cast; ring
  have hr1 : ∀ t ∈ Icc (0:ℝ) 1, ‖g1 t - g1 0 - t * g2 0‖ ≤ K * t ^ 2 / 2 :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => g1 t - g1 0 - t * g2 0)
      (fun t _ => (hr1d t).continuousAt.continuousWithinAt)
      (fun t _ => (hr1d t).hasDerivWithinAt) (by simp) hB1
      (fun t ht => by rw [Real.norm_eq_abs]; exact h2 t (Ico_subset_Icc_self ht))
  -- second step: `|g0 t − g0 0 − t g1 0 − t² g2 0/2| ≤ K t³/6`
  have hr0d : ∀ t, HasDerivAt (fun t => g0 t - g0 0 - t * g1 0 - t ^ 2 / 2 * g2 0)
      (g1 t - g1 0 - t * g2 0) t := fun t => by
    have := (((h0 t).sub_const (g0 0)).sub ((hasDerivAt_id' t).mul_const (g1 0))).sub
      (((hasDerivAt_pow 2 t).div_const 2).mul_const (g2 0))
    convert this using 1
    simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    ring
  have hB0 : ∀ t, HasDerivAt (fun t : ℝ => K * t ^ 3 / 6) (K * t ^ 2 / 2) t := fun t => by
    have := ((hasDerivAt_pow 3 t).const_mul K).div_const 6
    convert this using 1; push_cast; ring
  have hr0 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => g0 t - g0 0 - t * g1 0 - t ^ 2 / 2 * g2 0)
    (fun t _ => (hr0d t).continuousAt.continuousWithinAt)
    (fun t _ => (hr0d t).hasDerivWithinAt) (by simp) hB0
    (fun t ht => hr1 t (Ico_subset_Icc_self ht)) (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  rw [Real.norm_eq_abs] at hr0
  convert hr0 using 2 <;> ring

end Pilot.MA.AuxT

namespace Pilot.Proof.MA

open Pilot.MA.AuxT

/-- The second-order Taylor bound with remainder `M‖ξ‖³/6` on `ℝ³`. -/
theorem taylor3 : Pilot.Leaf.MA.taylor3 := by
  intro f M hf hM X ξ
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => X + t • ξ with hγdef
  have hγ : ∀ t, HasDerivAt γ ξ t := fun t => by
    have := ((hasDerivAt_id' t).smul_const ξ).const_add X
    rwa [one_smul] at this
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1d : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2d : Differentiable ℝ (iteratedFDeriv ℝ 2 f) :=
    hf.differentiable_iteratedFDeriv (by norm_num)
  have h0 : ∀ t, HasDerivAt (fun t => f (γ t)) (fderiv ℝ f (γ t) ξ) t := fun t =>
    (hfd (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have h1 : ∀ t, HasDerivAt (fun t => fderiv ℝ f (γ t) ξ)
      (iteratedFDeriv ℝ 2 f (γ t) ![ξ, ξ]) t := fun t => by
    have hL := (hf1d (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have := hL.clm_apply (hasDerivAt_const t ξ)
    convert this using 1
    · rfl
    · rw [iteratedFDeriv_two_apply]
      simp
  have h2d : ∀ t, HasDerivAt (fun t => iteratedFDeriv ℝ 2 f (γ t) ![ξ, ξ])
      ((fderiv ℝ (iteratedFDeriv ℝ 2 f) (γ t) ξ) ![ξ, ξ]) t := fun t => by
    have hL := (hD2d (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 3)) ℝ
      ![ξ, ξ]).hasFDerivAt.comp_hasDerivAt t hL
  have hb : ∀ t, ‖(fderiv ℝ (iteratedFDeriv ℝ 2 f) (γ t) ξ) ![ξ, ξ]‖ ≤ M * ‖ξ‖ ^ 3 := fun t => by
    have e1 := (fderiv ℝ (iteratedFDeriv ℝ 2 f) (γ t) ξ).le_opNorm ![ξ, ξ]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e1
    have e2 := (fderiv ℝ (iteratedFDeriv ℝ 2 f) (γ t)).le_opNorm ξ
    have e3 : ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) (γ t)‖ ≤ M := by
      rw [norm_fderiv_iteratedFDeriv]; exact hM _
    have hξ := norm_nonneg ξ
    calc ‖(fderiv ℝ (iteratedFDeriv ℝ 2 f) (γ t) ξ) ![ξ, ξ]‖
        ≤ ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) (γ t) ξ‖ * (‖ξ‖ * ‖ξ‖) := e1
      _ ≤ (‖fderiv ℝ (iteratedFDeriv ℝ 2 f) (γ t)‖ * ‖ξ‖) * (‖ξ‖ * ‖ξ‖) := by gcongr
      _ ≤ (M * ‖ξ‖) * (‖ξ‖ * ‖ξ‖) := by gcongr
      _ = M * ‖ξ‖ ^ 3 := by ring
  have h2 : ∀ t ∈ Icc (0:ℝ) 1, |iteratedFDeriv ℝ 2 f (γ t) ![ξ, ξ] -
      iteratedFDeriv ℝ 2 f (γ 0) ![ξ, ξ]| ≤ M * ‖ξ‖ ^ 3 * t := by
    intro t ht
    have := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := fun t => iteratedFDeriv ℝ 2 f (γ t) ![ξ, ξ])
      (fun t _ => (h2d t).continuousAt.continuousWithinAt)
      (fun t _ => (h2d t).hasDerivWithinAt) (fun t _ => hb t) t ht
    rw [Real.norm_eq_abs, sub_zero] at this
    exact this
  have key := taylor_1d h0 h1 h2
  have e0 : γ 0 = X := by simp [hγdef]
  have e1 : γ 1 = X + ξ := by simp [hγdef]
  rw [e0, e1] at key
  convert key using 2
  ring

end Pilot.Proof.MA
