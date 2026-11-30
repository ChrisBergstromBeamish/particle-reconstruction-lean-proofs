import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# The occupied-overlap bound, geometric manuscript (12)–(35)

HINT, msg_714: "Yes, and remember that our premise that it collapses everywhere at once
and separately in each internal dimension"
HINT, msg_864: "We needed a minimum distance in space and time so that the internal
spaces of the particle didn't interfere with themselves."

X = (x¹,x²,x³,ct). P1 supplies a common affine chart and Lebesgue measure. P2 uses
the completion in §3 (2). P3 translates exactly the same profile. P4 or P4b tests
the occupied overlap. P5–P6 enter only in the common physical-ruler estimate.
-/

namespace MinimumScale.Geometric

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology ContDiff

abbrev X := Fin 4 → ℝ
noncomputable abbrev L2 := MeasureTheory.Lp ℝ 2 (volume : Measure X)

noncomputable def translate (a : X) : L2 →ₗᵢ[ℝ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sub_right volume a)

noncomputable def overlap (f : L2) (a : X) : ℝ := ⟪f, translate a f⟫

/-- Both factors in the integral belong to the same normalized comparison space. -/
theorem overlap_integral (f : L2) (a : X) :
    overlap f a = ∫ x, f x * f (x - a) := by
  rw [overlap, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)] with x hx
  change inner ℝ (f x) _ = _
  rw [Real.inner_apply]
  simpa [translate, mul_comm, Function.comp_def] using congrArg (· * f x) hx

/-- Literal nonoverlap, manuscript (11). The profile is nonnegative almost everywhere. -/
theorem nonoverlap_iff (f : L2) (a : X) (hp : ∀ᵐ x, 0 ≤ f x) :
    overlap f a = 0 ↔ ∀ᵐ x, f x * f (x - a) = 0 := by
  have mp := measurePreserving_sub_right (volume : Measure X) a
  have hpa : ∀ᵐ x, 0 ≤ f (x - a) := mp.quasiMeasurePreserving.ae hp
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) f (translate a f)
  have he : (fun x => inner ℝ (f x) (translate a f x)) =ᵐ[volume]
      fun x => f x * f (x - a) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f mp] with x hx
    simpa [translate, Real.inner_apply, mul_comm, Function.comp_def] using congrArg (· * f x) hx
  rw [overlap_integral]
  exact integral_eq_zero_iff_of_nonneg_ae (hp.and hpa |>.mono fun _ h => mul_nonneg h.1 h.2)
    (hi.congr he)

/-- The same occupied-overlap comparison in the opposite time/space direction. -/
theorem overlap_neg (f : L2) (a : X) : overlap f (-a) = overlap f a := by
  rw [overlap_integral, overlap_integral]
  simpa [sub_neg_eq_add, mul_comm] using
    integral_add_right_eq_self (fun x : X => f x * f (x - a)) a

noncomputable def K (g : Fin 4 → L2) (i j : Fin 4) : ℝ := ⟪g i, g j⟫
noncomputable def quad (g : Fin 4 → L2) (a : X) : ℝ :=
  ∑ i, ∑ j, a i * a j * K g i j

theorem tensor_integral (g : Fin 4 → L2) (i j : Fin 4) :
    K g i j = ∫ x, g i x * g j x := by
  simp [K, MeasureTheory.L2.inner_def, mul_comm]

theorem tensor_norm (g : Fin 4 → L2) (a : X) :
    quad g a = ‖∑ i, a i • g i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [quad, K, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]

/-- Smooth compact approximants of the manuscript's H¹ completion. -/
structure TestProfile where
  f : X → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

namespace TestProfile

variable (u : TestProfile)

theorem mem : MemLp u.f 2 volume := u.smooth.continuous.memLp_of_hasCompactSupport u.compact

noncomputable def D (a x : X) : ℝ := fderiv ℝ u.f x a

theorem continuous_D (a : X) : Continuous (u.D a) :=
  (u.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem mem_D (a : X) : MemLp (u.D a) 2 volume :=
  (u.continuous_D a).memLp_of_hasCompactSupport (u.compact.fderiv_apply ℝ a)

noncomputable def value : L2 := u.mem.toLp _
noncomputable def deriv (a : X) : L2 := (u.mem_D a).toLp _

/-- On a unit interval, integrating (g - mean g)² gives the squared-mean bound. -/
theorem mean_square (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ s in (0 : ℝ)..1, g s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (g s) ^ 2 := by
  let m := ∫ s in (0 : ℝ)..1, g s
  have hm : 0 ≤ ∫ s in (0 : ℝ)..1, (g s ^ 2 - 2 * m * g s) + m ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun s _ => by nlinarith [sq_nonneg (g s - m)])
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at hm
  · simp only [sub_zero, smul_eq_mul, one_mul] at hm
    change m ^ 2 ≤ _
    change 0 ≤ _ - 2 * m * m + m ^ 2 at hm
    linarith
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem segment_bound (a x : X) :
    (u.f x - u.f (x - a)) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (u.D a (x - s • a)) ^ 2 := by
  have hg : Continuous (fun s : ℝ => u.D a (x - s • a)) :=
    (u.continuous_D a).comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => u.f (x - t • a)) (-u.D a (x - s • a)) s := by
    have hh := (u.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s x).sub ((hasDerivAt_id s).smul_const a))
    simpa [Function.comp_def, D] using hh
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun s _ => hd s) (hg.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at ft
  simp only [one_smul, zero_smul, sub_zero] at ft
  have hmean : (∫ s in (0 : ℝ)..1, u.D a (x - s • a)) = u.f x - u.f (x - a) := by linarith
  rw [← hmean]
  exact mean_square _ hg

theorem norm_sq_toLp {f : X → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, pow_two]

/-- Fubini followed by translation of Lebesgue measure, manuscript (18). -/
theorem smooth_bound (a : X) : ‖u.value - translate a u.value‖ ^ 2 ≤ ‖u.deriv a‖ ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let F := fun (s : ℝ) (x : X) => (u.D a (x - s • a)) ^ 2
  have hcont : Continuous (Function.uncurry F) :=
    ((u.continuous_D a).comp (continuous_snd.sub (continuous_fst.smul continuous_const))).pow 2
  have hshift (s : ℝ) : (∫ x, F s x) = ∫ x, (u.D a x) ^ 2 :=
    integral_sub_right_eq_self (fun x => (u.D a x) ^ 2) (s • a)
  have hprod : Integrable (Function.uncurry F) (ν.prod volume) := by
    apply (integrable_prod_iff hcont.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro s
      exact ((u.mem_D a).comp_measurePreserving
        (measurePreserving_sub_right volume (s • a))).integrable_sq
    · have eqn (s : ℝ) : (∫ x, ‖F s x‖) = ∫ x, (u.D a x) ^ 2 := by
        simpa only [F, Real.norm_eq_abs, abs_pow, sq_abs] using hshift s
      change Integrable (fun s => ∫ x, ‖F s x‖) ν
      simp_rw [eqn]
      exact integrableOn_const (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤)
  have htrans := u.mem.comp_measurePreserving (measurePreserving_sub_right volume a)
  change ‖u.mem.toLp _ - Lp.compMeasurePreserving _ _ (u.mem.toLp _)‖ ^ 2 ≤ _
  rw [Lp.toLp_compMeasurePreserving, ← MemLp.toLp_sub, norm_sq_toLp, deriv, norm_sq_toLp]
  calc
    _ ≤ ∫ x, ∫ s, F s x ∂ν := by
      apply integral_mono (u.mem.sub htrans).integrable_sq hprod.swap.integral_prod_left
      intro x
      change (u.f x - u.f (x - a)) ^ 2 ≤ ∫ s in Ioc (0 : ℝ) 1, (u.D a (x - s • a)) ^ 2
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact u.segment_bound a x
    _ = ∫ s, (∫ x, F s x) ∂ν := (integral_integral_swap hprod).symm
    _ = _ := by
      simp_rw [hshift]
      simp [ν, Measure.real, Real.volume_Ioc]

end TestProfile

/-- Closure of smooth graphs in the function and first-derivative norms, §3 (2).
The finite-dimensional directional condition is equivalent to componentwise convergence. -/
def H1 (f : L2) (g : Fin 4 → L2) : Prop :=
  ∃ u : ℕ → TestProfile, Tendsto (fun n => (u n).value) atTop (𝓝 f) ∧
    ∀ a : X, Tendsto (fun n => (u n).deriv a) atTop (𝓝 (∑ i, a i • g i))

/-- It suffices to converge on the four partial derivatives in (2). -/
theorem of_component_limits (u : ℕ → TestProfile) (f : L2) (g : Fin 4 → L2)
    (hv : Tendsto (fun n => (u n).value) atTop (𝓝 f))
    (hg : ∀ i : Fin 4, Tendsto (fun n => (u n).deriv (Pi.single i 1)) atTop (𝓝 (g i))) :
    H1 f g := by
  refine ⟨u, hv, fun a => ?_⟩
  have hcoord : (∑ i, a i • (Pi.single i (1 : ℝ) : X)) = a := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, apply_ite]
  have hadd (w : TestProfile) :
      w.deriv a = ∑ i, a i • w.deriv (Pi.single i 1) := by
    apply Lp.ext
    have hcoeff (i : Fin 4) : (fun x => (a i • w.deriv (Pi.single i 1) : L2) x) =ᵐ[volume]
        fun x => a i * w.D (Pi.single i 1) x := by
      filter_upwards [Lp.coeFn_smul (a i) (w.deriv (Pi.single i 1)),
        (w.mem_D (Pi.single i 1)).coeFn_toLp] with x hx hy
      simpa [TestProfile.deriv, Pi.smul_apply, smul_eq_mul, hy] using hx
    filter_upwards [(w.mem_D a).coeFn_toLp,
      Lp.coeFn_finsetSum Finset.univ (fun i => a i • w.deriv (Pi.single i 1)),
      ae_all_iff.mpr hcoeff] with x hx hy hz
    change w.deriv a x = _ at hx
    rw [hx, hy, Finset.sum_apply]
    calc
      w.D a x = (fderiv ℝ w.f x) (∑ i, a i • (Pi.single i (1 : ℝ) : X)) := by rw [hcoord]; rfl
      _ = _ := by simp [map_sum, hz, TestProfile.D, smul_eq_mul]
  simp_rw [hadd]
  exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.smul (hg i))

theorem translation_bound {f : L2} {g : Fin 4 → L2} (h : H1 f g) (a : X) :
    ‖f - translate a f‖ ^ 2 ≤ quad g a := by
  obtain ⟨u, hu, hg⟩ := h
  rw [tensor_norm]
  exact le_of_tendsto_of_tendsto' ((hu.sub (((translate a).continuous.tendsto _).comp hu)).norm.pow 2)
    ((hg a).norm.pow 2) (fun n => (u n).smooth_bound a)

theorem geometric_bound {f : L2} {g : Fin 4 → L2}
    (h : H1 f g) (hn : ‖f‖ = 1) (a : X) : 2 * (1 - overlap f a) ≤ quad g a := by
  have hh := translation_bound h a
  rw [norm_sub_sq_real, (translate a).norm_map, hn] at hh
  unfold overlap
  linarith

theorem excluded {f : L2} {g : Fin 4 → L2} (h : H1 f g) (hn : ‖f‖ = 1)
    (a : X) {η : ℝ} (hP4b : overlap f a ≤ η) : 2 * (1 - η) ≤ quad g a := by
  linarith [geometric_bound h hn a]

theorem literal_separation {f : L2} {g : Fin 4 → L2} (h : H1 f g) (hn : ‖f‖ = 1)
    (a : X) (hP4 : overlap f a = 0) : 2 ≤ quad g a := by
  simpa using excluded h hn a hP4.le

/-- The forbidden open neighbourhood of zero is common to all directions of a fixed profile. -/
theorem excluded_near_zero {f : L2} {g : Fin 4 → L2} (h : H1 f g) (hn : ‖f‖ = 1)
    {η : ℝ} (hη : η < 1) : ∀ᶠ a in 𝓝 (0 : X), η < overlap f a := by
  have hc : Continuous (quad g) := by unfold quad; fun_prop
  have hz : quad g 0 < 2 * (1 - η) := by simp [quad]; linarith
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hz] with a ha
  linarith [geometric_bound h hn a]

/-- A single coordinate, including the fourth length coordinate cΔt. -/
theorem axis_separation {f : L2} {g : Fin 4 → L2} (h : H1 f g) (hn : ‖f‖ = 1)
    (i : Fin 4) (z : ℝ) {η : ℝ} (hη : overlap f (Pi.single i z) ≤ η) :
    2 * (1 - η) ≤ z ^ 2 * K g i i := by
  have hh := excluded h hn _ hη
  simpa [quad, Pi.single_apply, Finset.mul_sum, pow_two] using hh

/-- Translation in L² varies continuously, so an occupied-overlap sublevel is closed. -/
theorem continuous_overlap (f : L2) : Continuous (overlap f) := by
  let shift : C(X, C(X, X)) := ContinuousMap.curry
    ⟨fun p : X × X => p.2 - p.1, continuous_snd.sub continuous_fst⟩
  have ht : Continuous (fun a : X => translate a f) :=
    continuous_const.compMeasurePreservingLp shift.continuous
      (fun a => measurePreserving_sub_right volume a) (by norm_num)
  exact continuous_const.inner ht

/-- Manuscript §5.8. A positive ruler is written d(a) = ‖R a‖₂. On a nonempty
closed admission set the least distance is attained. Nonemptiness is explicit. -/
theorem attained_on_closed_set {f : L2} {g : Fin 4 → L2} (h : H1 f g) (hn : ‖f‖ = 1)
    (R : X ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) {η : ℝ} (hη : η < 1)
    (S : Set X) (hS : IsClosed S) (hne : S.Nonempty)
    (hadm : ∀ a ∈ S, overlap f a ≤ η) :
    ∃ a ∈ S, 0 < ‖R a‖ ∧ ∀ b ∈ S, ‖R a‖ ≤ ‖R b‖ := by
  have hc : IsClosed (R '' S) := R.toHomeomorph.isClosedMap S hS
  obtain ⟨_, ⟨a, ha, rfl⟩, hmin⟩ := hc.exists_infDist_eq_dist (hne.image R) 0
  have hpos : R a ≠ 0 := by
    intro hz
    have he : a = 0 := R.injective (hz.trans R.map_zero.symm)
    subst a
    have hh := excluded h hn 0 (hadm 0 ha)
    simp [quad] at hh
    linarith
  refine ⟨a, ha, norm_pos_iff.mpr hpos, fun b hb => ?_⟩
  have hl := Metric.infDist_le_dist_of_mem (x := 0) (mem_image_of_mem R hb)
  rw [hmin] at hl
  simpa using hl

/-- P5–P6, pointwise application of the common quadratic-form bound on the class. -/
theorem ruler_floor {f : L2} {g : Fin 4 → L2} (h : H1 f g) (hn : ‖f‖ = 1)
    (a : X) {η ηmax Λ d : ℝ} (hP4b : overlap f a ≤ η) (hη : η ≤ ηmax)
    (hmax : ηmax < 1) (hΛ : 0 < Λ) (hd : 0 ≤ d) (hP6 : quad g a ≤ Λ ^ 2 * d ^ 2) :
    0 < Real.sqrt (2 * (1 - ηmax)) / Λ ∧ Real.sqrt (2 * (1 - ηmax)) / Λ ≤ d := by
  have hh := excluded h hn a hP4b
  have hpos : 0 < 2 * (1 - ηmax) := by linarith
  refine ⟨div_pos (Real.sqrt_pos.2 hpos) hΛ, (div_le_iff₀ hΛ).mpr ?_⟩
  apply (Real.sqrt_le_iff).mpr
  exact ⟨mul_nonneg hd hΛ.le, by nlinarith⟩

end MinimumScale.Geometric
