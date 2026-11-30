import Patterns.Analysis.Variation
import Patterns.Analysis.Flavour

/-!
# Pilot.R.Rect: states given on the closed rectangle (track R, decomposition pilot, 29 November 2026)

The repair of the three mismatches of the audit's section 0 (b) item 1 (`Q.VAR.euler`, `Q.VAR.Jdot`,
`F.WAVE.var`) and of the claims that need the same carrier (`F.WAVE.modalE`, `F.PORT.copy`,
`F.PORT.reflect`).

The source states its smooth states on the closed rectangle `[0, T] × [0, L]` of clock readings and internal
positions, with fixed ends (Q235-252, F414-437). Agent B's `Patterns.Analysis.Variation` asks for fields with
continuous partial derivatives on all of `ℝ × ℝ`. Here a state is given **on the closed rectangle only**:
`RTrial T L` has values and first partial derivatives there, the derivatives being one-sided at the edges
(`HasDerivWithinAt` on the closed interval), and continuous on the closed rectangle; `RField T L` adds the two
second derivatives `u_ττ`, `u_ξξ`. Nothing is assumed outside the rectangle, and no mixed derivative is used.
Every state that is `C²` up to the boundary of the rectangle is one of these, so each theorem below holds for at
least the source's class of states (rule 9: the class is wider, not narrower).

The proofs read a function on the closed rectangle through the nearest-point projection onto it (`cl`), which
leaves it unchanged on the rectangle and makes it continuous on the plane, so that agent B's certified integral
lemmas (`iint_add`, `iint_swap`, `eq_zero_of_pairings`, ...) apply to it. This device is mathematics of the
proof; it adds no hypothesis and extends no state.

Physical premises (contract B2): the actions are the stated Forms, Q0 (Q235-252) and F0 = I-fl P1-P3
(F414-421), **UNTRACED** physical selections. They enter only as the integrands of `act`, `actQ`, `actF` and the
energies, never as a hypothesis that carries a claimed step.
-/

open Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

namespace Pilot.R.Rect

open Patterns.Analysis.Variation (bump bump_contDiff bump_nonneg bump_pos bump_eq_zero Localized
  eq_zero_of_pairings cont_inner iint_add iint_sub iint_swap)

/-- The closed rectangle `[0, T] × [0, L]`. -/
def Box (T L : ℝ) : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 L

/-! ## Reading a function on the closed rectangle through the projection onto it -/

section Clamp

variable {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
include hT hL

/-- `f` read at the nearest point of the closed rectangle. A device of the proofs. -/
noncomputable def cl (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun τ ξ => f (projIcc 0 T hT τ) (projIcc 0 L hL ξ)

lemma cl_eq {f : ℝ → ℝ → ℝ} {τ ξ : ℝ} (hτ : τ ∈ Icc 0 T) (hξ : ξ ∈ Icc 0 L) :
    cl hT hL f τ ξ = f τ ξ := by
  simp only [cl, projIcc_of_mem hT hτ, projIcc_of_mem hL hξ]

lemma cl_cont {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Box T L)) :
    Continuous (Function.uncurry (cl hT hL f)) := by
  have h : Function.uncurry (cl hT hL f) = Function.uncurry f ∘
      (fun z : ℝ × ℝ => ((projIcc 0 T hT z.1 : ℝ), (projIcc 0 L hL z.2 : ℝ))) := rfl
  rw [h]
  refine hf.comp_continuous ?_ (fun z => ⟨(projIcc 0 T hT z.1).2, (projIcc 0 L hL z.2).2⟩)
  exact (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))

lemma iint_congr {f g : ℝ → ℝ → ℝ} (h : ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, f τ ξ = g τ ξ) :
    ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, f τ ξ = ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, g τ ξ := by
  refine intervalIntegral.integral_congr (fun τ hτ => ?_)
  rw [uIcc_of_le hT] at hτ
  refine intervalIntegral.integral_congr (fun ξ hξ => ?_)
  rw [uIcc_of_le hL] at hξ
  exact h τ hτ ξ hξ

lemma iint_cl (f : ℝ → ℝ → ℝ) :
    ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, f τ ξ = ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, cl hT hL f τ ξ :=
  iint_congr hT hL (fun _ hτ _ hξ => (cl_eq hT hL hτ hξ).symm)

lemma iint_add_on {f g : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Box T L))
    (hg : ContinuousOn (Function.uncurry g) (Box T L)) :
    ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, (f τ ξ + g τ ξ) =
      (∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, f τ ξ) + ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, g τ ξ := by
  rw [iint_cl hT hL f, iint_cl hT hL g, iint_cl hT hL (fun τ ξ => f τ ξ + g τ ξ)]
  exact iint_add (cl_cont hT hL hf) (cl_cont hT hL hg) T 0 L

lemma iint_sub_on {f g : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Box T L))
    (hg : ContinuousOn (Function.uncurry g) (Box T L)) :
    ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, (f τ ξ - g τ ξ) =
      (∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, f τ ξ) - ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, g τ ξ := by
  rw [iint_cl hT hL f, iint_cl hT hL g, iint_cl hT hL (fun τ ξ => f τ ξ - g τ ξ)]
  exact iint_sub (cl_cont hT hL hf) (cl_cont hT hL hg) T 0 L

omit hT hL in
lemma iint_const_mul' (c : ℝ) (f : ℝ → ℝ → ℝ) :
    ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, c * f τ ξ = c * ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, f τ ξ := by
  simp_rw [intervalIntegral.integral_const_mul]

lemma iint_swap_on {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Box T L)) :
    ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, f τ ξ = ∫ ξ in (0:ℝ)..L, ∫ τ in (0:ℝ)..T, f τ ξ := by
  rw [iint_cl hT hL f, iint_swap (cl_cont hT hL hf) T 0 L]
  refine intervalIntegral.integral_congr (fun ξ hξ => ?_)
  rw [uIcc_of_le hL] at hξ
  refine intervalIntegral.integral_congr (fun τ hτ => ?_)
  rw [uIcc_of_le hT] at hτ
  exact cl_eq hT hL hτ hξ

/-- The inner integral of a function continuous on the closed rectangle is continuous on `[0, T]`. -/
lemma cont_inner_on {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Box T L)) :
    ContinuousOn (fun τ => ∫ ξ in (0:ℝ)..L, f τ ξ) (Icc 0 T) := by
  refine (cont_inner (cl_cont hT hL hf) 0 L).continuousOn.congr (fun τ hτ => ?_)
  refine intervalIntegral.integral_congr (fun ξ hξ => ?_)
  rw [uIcc_of_le hL] at hξ
  exact (cl_eq hT hL hτ hξ).symm

end Clamp

lemma slice_t {T L : ℝ} {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Box T L)) {ξ : ℝ}
    (hξ : ξ ∈ Icc 0 L) : ContinuousOn (fun τ => f τ ξ) (Icc 0 T) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hτ => ⟨hτ, hξ⟩)

lemma slice_x {T L : ℝ} {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Box T L)) {τ : ℝ}
    (hτ : τ ∈ Icc 0 T) : ContinuousOn (fun ξ => f τ ξ) (Icc 0 L) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hξ => ⟨hτ, hξ⟩)

/-- Integration by parts on a closed interval for one-sided derivatives at the ends. -/
lemma ibp_slice {a b : ℝ} (hab : a ≤ b) {u v u' v' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x)
    (hv : ∀ x ∈ Icc a b, HasDerivWithinAt v (v' x) (Icc a b) x)
    (hu' : ContinuousOn u' (Icc a b)) (hv' : ContinuousOn v' (Icc a b)) :
    ∫ x in a..b, u x * v' x = u b * v b - u a * v a - ∫ x in a..b, u' x * v x := by
  rw [← uIcc_of_le hab] at hu hv hu' hv'
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv
    hu'.intervalIntegrable hv'.intervalIntegrable

lemma intInt_of_cont {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 L)) :
    IntervalIntegrable f volume 0 L := by
  rw [← uIcc_of_le hL] at h
  exact h.intervalIntegrable

/-- A continuous function with zero derivative on `(0, T)` is constant on `[0, T]`. -/
lemma const_of_deriv_zero {T : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ τ ∈ Ioo 0 T, HasDerivAt f 0 τ) : ∀ τ ∈ Icc 0 T, f τ = f 0 := by
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with h | h
  · rw [← h]
  · obtain ⟨c, _, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0:ℝ)) h
      (hc.mono (Icc_subset_Icc le_rfl hτ.2))
      (fun x hx => hd x ⟨hx.1, lt_of_lt_of_le hx.2 hτ.2⟩)
    have : f τ - f 0 = 0 := by
      have := hc'.symm
      rw [div_eq_zero_iff] at this
      rcases this with h1 | h1
      · exact h1
      · exact absurd h1 (by linarith)
    linarith

/-- Differentiation under the integral in the clock reading at an interior reading, for an integrand and a
time derivative continuous on the closed rectangle (one-sided derivatives at the edges allowed). -/
lemma hasDerivAt_int_on {T L : ℝ} (hL : 0 ≤ L) {F F' : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Box T L)) (hF' : ContinuousOn (Function.uncurry F') (Box T L))
    (hd : ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, HasDerivWithinAt (fun t => F t ξ) (F' τ ξ) (Icc 0 T) τ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo 0 T) :
    HasDerivAt (fun τ => ∫ ξ in (0:ℝ)..L, F τ ξ) (∫ ξ in (0:ℝ)..L, F' τ₀ ξ) τ₀ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'
  have hIoc : uIoc (0:ℝ) L ⊆ Icc 0 L := by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self
  have meas : ∀ τ ∈ Icc 0 T, ∀ G : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry G) (Box T L) →
      AEStronglyMeasurable (G τ) (volume.restrict (uIoc 0 L)) := by
    intro τ hτ G hG
    exact ((slice_x hG hτ).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono hIoc le_rfl)
  have hnhds : Ioo 0 T ∈ 𝓝 τ₀ := Ioo_mem_nhds hτ₀.1 hτ₀.2
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := L) (F := F) (F' := F') (x₀ := τ₀) (bound := fun _ => C) (s := Ioo 0 T) hnhds
    (eventually_of_mem hnhds (fun τ hτ => meas τ (Ioo_subset_Icc_self hτ) F hF))
    (intInt_of_cont hL (slice_x hF (Ioo_subset_Icc_self hτ₀)))
    (meas τ₀ (Ioo_subset_Icc_self hτ₀) F' hF')
    (ae_of_all _ (fun ξ hξ τ hτ => by
      have := hC (τ, ξ) ⟨Ioo_subset_Icc_self hτ, hIoc hξ⟩
      simpa using this))
    intervalIntegrable_const
    (ae_of_all _ (fun ξ hξ τ hτ =>
      (hd τ (Ioo_subset_Icc_self hτ) ξ (hIoc hξ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)))
  exact key.2

/-! ## States on the closed rectangle -/

/-- A state on the closed rectangle `[0, T] × [0, L]`: values and first partial derivatives there, the
derivatives one-sided at the edges, all continuous on the closed rectangle. Nothing outside is used. -/
structure RTrial (T L : ℝ) where
  val : ℝ → ℝ → ℝ
  dt : ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ
  has_dt : ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, HasDerivWithinAt (fun t => val t ξ) (dt τ ξ) (Icc 0 T) τ
  has_dx : ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, HasDerivWithinAt (fun x => val τ x) (dx τ ξ) (Icc 0 L) ξ
  cont_val : ContinuousOn (Function.uncurry val) (Box T L)
  cont_dt : ContinuousOn (Function.uncurry dt) (Box T L)
  cont_dx : ContinuousOn (Function.uncurry dx) (Box T L)

/-- A state on the closed rectangle with the two second derivatives `u_ττ`, `u_ξξ` (no mixed derivative). -/
structure RField (T L : ℝ) extends RTrial T L where
  dtt : ℝ → ℝ → ℝ
  dxx : ℝ → ℝ → ℝ
  has_dtt : ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, HasDerivWithinAt (fun t => dt t ξ) (dtt τ ξ) (Icc 0 T) τ
  has_dxx : ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, HasDerivWithinAt (fun x => dx τ x) (dxx τ ξ) (Icc 0 L) ξ
  cont_dtt : ContinuousOn (Function.uncurry dtt) (Box T L)
  cont_dxx : ContinuousOn (Function.uncurry dxx) (Box T L)

variable {T L : ℝ}

/-- The trial `u + ε δ`. -/
def RTrial.addSmul (u δ : RTrial T L) (ε : ℝ) : RTrial T L where
  val τ ξ := u.val τ ξ + ε * δ.val τ ξ
  dt τ ξ := u.dt τ ξ + ε * δ.dt τ ξ
  dx τ ξ := u.dx τ ξ + ε * δ.dx τ ξ
  has_dt τ hτ ξ hξ := (u.has_dt τ hτ ξ hξ).add ((δ.has_dt τ hτ ξ hξ).const_mul ε)
  has_dx τ hτ ξ hξ := (u.has_dx τ hτ ξ hξ).add ((δ.has_dx τ hτ ξ hξ).const_mul ε)
  cont_val := u.cont_val.add (continuousOn_const.mul δ.cont_val)
  cont_dt := u.cont_dt.add (continuousOn_const.mul δ.cont_dt)
  cont_dx := u.cont_dx.add (continuousOn_const.mul δ.cont_dx)

/-- The zero state. -/
def RTrial.zero : RTrial T L where
  val _ _ := 0
  dt _ _ := 0
  dx _ _ := 0
  has_dt _ _ _ _ := hasDerivWithinAt_const _ _ _
  has_dx _ _ _ _ := hasDerivWithinAt_const _ _ _
  cont_val := continuousOn_const
  cont_dt := continuousOn_const
  cont_dx := continuousOn_const

/-- The product variation `(τ, ξ) ↦ φ(τ) ψ(ξ)` of two `C¹` functions of the line, read on the rectangle. -/
noncomputable def prodR (T L : ℝ) (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) :
    RTrial T L where
  val τ ξ := φ τ * ψ ξ
  dt τ ξ := deriv φ τ * ψ ξ
  dx τ ξ := φ τ * deriv ψ ξ
  has_dt τ _ ξ _ := (((hφ.differentiable one_ne_zero) τ).hasDerivAt.mul_const (ψ ξ)).hasDerivWithinAt
  has_dx τ _ ξ _ := (((hψ.differentiable one_ne_zero) ξ).hasDerivAt.const_mul (φ τ)).hasDerivWithinAt
  cont_val := ((hφ.continuous.comp continuous_fst).mul (hψ.continuous.comp continuous_snd)).continuousOn
  cont_dt := (((hφ.continuous_deriv le_rfl).comp continuous_fst).mul
    (hψ.continuous.comp continuous_snd)).continuousOn
  cont_dx := ((hφ.continuous.comp continuous_fst).mul
    ((hψ.continuous_deriv le_rfl).comp continuous_snd)).continuousOn

lemma c1_of_smooth {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) : ContDiff ℝ 1 φ :=
  h.of_le (by exact_mod_cast le_top)

/-- Agent B's bump is `C^∞`. -/
lemma bump_smooth (p q : ℝ) : ContDiff ℝ ∞ (bump p q) := by
  show ContDiff ℝ ∞ (fun t => expNegInvGlue ((t - p) * (q - t)))
  exact expNegInvGlue.contDiff.comp (by fun_prop)

/-! ## The quadratic action and its first variation -/

/-- `(c₁/2) ∫₀ᵀ ∫₀ᴸ (w_τ² − c₂ w_ξ²) dξ dτ`. -/
noncomputable def act (c₁ c₂ T L : ℝ) (w : RTrial T L) : ℝ :=
  c₁ / 2 * ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, (w.dt τ ξ ^ 2 - c₂ * w.dx τ ξ ^ 2)

/-- The bilinear term of the action. -/
noncomputable def pair (c₂ T L : ℝ) (u δ : RTrial T L) : ℝ :=
  ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, (u.dt τ ξ * δ.dt τ ξ - c₂ * (u.dx τ ξ * δ.dx τ ξ))

section Variation

variable (hT : 0 ≤ T) (hL : 0 ≤ L)
include hT hL

theorem act_addSmul (c₁ c₂ : ℝ) (u δ : RTrial T L) (ε : ℝ) :
    act c₁ c₂ T L (u.addSmul δ ε) =
      act c₁ c₂ T L u + ε * (c₁ * pair c₂ T L u δ) + ε ^ 2 * act c₁ c₂ T L δ := by
  have hA : ContinuousOn (Function.uncurry fun τ ξ => u.dt τ ξ ^ 2 - c₂ * u.dx τ ξ ^ 2) (Box T L) :=
    (u.cont_dt.pow 2).sub (continuousOn_const.mul (u.cont_dx.pow 2))
  have hB : ContinuousOn (Function.uncurry fun τ ξ => δ.dt τ ξ ^ 2 - c₂ * δ.dx τ ξ ^ 2) (Box T L) :=
    (δ.cont_dt.pow 2).sub (continuousOn_const.mul (δ.cont_dx.pow 2))
  have hP : ContinuousOn (Function.uncurry fun τ ξ =>
      u.dt τ ξ * δ.dt τ ξ - c₂ * (u.dx τ ξ * δ.dx τ ξ)) (Box T L) :=
    (u.cont_dt.mul δ.cont_dt).sub (continuousOn_const.mul (u.cont_dx.mul δ.cont_dx))
  have hP2 : ContinuousOn (Function.uncurry fun τ ξ =>
      (2 * ε) * (u.dt τ ξ * δ.dt τ ξ - c₂ * (u.dx τ ξ * δ.dx τ ξ))) (Box T L) :=
    continuousOn_const.mul hP
  have hB2 : ContinuousOn (Function.uncurry fun τ ξ =>
      ε ^ 2 * (δ.dt τ ξ ^ 2 - c₂ * δ.dx τ ξ ^ 2)) (Box T L) := continuousOn_const.mul hB
  have hAP : ContinuousOn (Function.uncurry fun τ ξ => (u.dt τ ξ ^ 2 - c₂ * u.dx τ ξ ^ 2) +
      (2 * ε) * (u.dt τ ξ * δ.dt τ ξ - c₂ * (u.dx τ ξ * δ.dx τ ξ))) (Box T L) := hA.add hP2
  have hpt : ∀ τ ξ, ((u.addSmul δ ε).dt τ ξ ^ 2 - c₂ * (u.addSmul δ ε).dx τ ξ ^ 2) =
      ((u.dt τ ξ ^ 2 - c₂ * u.dx τ ξ ^ 2) +
        (2 * ε) * (u.dt τ ξ * δ.dt τ ξ - c₂ * (u.dx τ ξ * δ.dx τ ξ))) +
        ε ^ 2 * (δ.dt τ ξ ^ 2 - c₂ * δ.dx τ ξ ^ 2) := by
    intro τ ξ
    simp only [RTrial.addSmul]
    ring
  unfold act pair
  simp_rw [hpt]
  rw [iint_add_on hT hL hAP hB2, iint_add_on hT hL hA hP2, iint_const_mul', iint_const_mul']
  ring

theorem hasDerivAt_act_addSmul (c₁ c₂ : ℝ) (u δ : RTrial T L) :
    HasDerivAt (fun ε => act c₁ c₂ T L (u.addSmul δ ε)) (c₁ * pair c₂ T L u δ) 0 := by
  simp_rw [act_addSmul hT hL c₁ c₂ u δ]
  have h1 : HasDerivAt (fun ε : ℝ => ε * (c₁ * pair c₂ T L u δ)) (c₁ * pair c₂ T L u δ) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (c₁ * pair c₂ T L u δ)
  have h2 : HasDerivAt (fun ε : ℝ => ε ^ 2 * act c₁ c₂ T L δ) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0:ℝ)).mul_const (act c₁ c₂ T L δ))
  have h3 := ((hasDerivAt_const (0:ℝ) (act c₁ c₂ T L u)).add h1).add h2
  convert h3 using 1
  ring

/-- Integration by parts in both variables: for a variation vanishing on the four sides of the closed
rectangle, the bilinear term is the interior pairing with the wave operator. -/
theorem pair_eq_interior (c₂ : ℝ) (u : RField T L) (δ : RTrial T L)
    (h0 : ∀ ξ ∈ Icc 0 L, δ.val 0 ξ = 0) (hTT : ∀ ξ ∈ Icc 0 L, δ.val T ξ = 0)
    (ha : ∀ τ ∈ Icc 0 T, δ.val τ 0 = 0) (hb : ∀ τ ∈ Icc 0 T, δ.val τ L = 0) :
    pair c₂ T L u.toRTrial δ =
      -∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, (u.dtt τ ξ - c₂ * u.dxx τ ξ) * δ.val τ ξ := by
  have c_tt : ContinuousOn (Function.uncurry fun τ ξ => u.dt τ ξ * δ.dt τ ξ) (Box T L) :=
    u.cont_dt.mul δ.cont_dt
  have c_xx : ContinuousOn (Function.uncurry fun τ ξ => c₂ * (u.dx τ ξ * δ.dx τ ξ)) (Box T L) :=
    continuousOn_const.mul (u.cont_dx.mul δ.cont_dx)
  have c_a : ContinuousOn (Function.uncurry fun τ ξ => u.dtt τ ξ * δ.val τ ξ) (Box T L) :=
    u.cont_dtt.mul δ.cont_val
  have c_b : ContinuousOn (Function.uncurry fun τ ξ => c₂ * (u.dxx τ ξ * δ.val τ ξ)) (Box T L) :=
    continuousOn_const.mul (u.cont_dxx.mul δ.cont_val)
  have ibp_t : ∀ ξ ∈ Icc 0 L, ∫ τ in (0:ℝ)..T, u.dt τ ξ * δ.dt τ ξ =
      -∫ τ in (0:ℝ)..T, u.dtt τ ξ * δ.val τ ξ := by
    intro ξ hξ
    have := ibp_slice hT (u := fun t => u.dt t ξ) (v := fun t => δ.val t ξ)
      (u' := fun t => u.dtt t ξ) (v' := fun t => δ.dt t ξ)
      (fun t ht => u.has_dtt t ht ξ hξ) (fun t ht => δ.has_dt t ht ξ hξ)
      (slice_t u.cont_dtt hξ) (slice_t δ.cont_dt hξ)
    rw [this, h0 ξ hξ, hTT ξ hξ]
    ring
  have ibp_x : ∀ τ ∈ Icc 0 T, ∫ ξ in (0:ℝ)..L, u.dx τ ξ * δ.dx τ ξ =
      -∫ ξ in (0:ℝ)..L, u.dxx τ ξ * δ.val τ ξ := by
    intro τ hτ
    have := ibp_slice hL (u := fun x => u.dx τ x) (v := fun x => δ.val τ x)
      (u' := fun x => u.dxx τ x) (v' := fun x => δ.dx τ x)
      (fun x hx => u.has_dxx τ hτ x hx) (fun x hx => δ.has_dx τ hτ x hx)
      (slice_x u.cont_dxx hτ) (slice_x δ.cont_dx hτ)
    rw [this, ha τ hτ, hb τ hτ]
    ring
  unfold pair
  rw [iint_sub_on hT hL c_tt c_xx]
  have e1 : ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, u.dt τ ξ * δ.dt τ ξ =
      -∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, u.dtt τ ξ * δ.val τ ξ := by
    rw [iint_swap_on hT hL c_tt, iint_swap_on hT hL c_a, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun ξ hξ => ?_)
    rw [uIcc_of_le hL] at hξ
    exact ibp_t ξ hξ
  have e2 : ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, c₂ * (u.dx τ ξ * δ.dx τ ξ) =
      -∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, c₂ * (u.dxx τ ξ * δ.val τ ξ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun τ hτ => ?_)
    rw [uIcc_of_le hT] at hτ
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ibp_x τ hτ]
    ring
  rw [e1, e2]
  have hsplit : ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, (u.dtt τ ξ - c₂ * u.dxx τ ξ) * δ.val τ ξ =
      (∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, u.dtt τ ξ * δ.val τ ξ) -
        ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, c₂ * (u.dxx τ ξ * δ.val τ ξ) := by
    rw [← iint_sub_on hT hL c_a c_b]
    refine iint_congr hT hL (fun τ _ ξ _ => ?_)
    ring
  rw [hsplit]
  ring

/-- Integration by parts for a variation vanishing at the two clock ends only: the bilinear term is the
interior pairing plus the spatial boundary term `−c₂ ∫₀ᵀ [u_ξ δ]₀ᴸ dτ`. -/
theorem pair_eq_bdry (c₂ : ℝ) (u : RField T L) (δ : RTrial T L)
    (h0 : ∀ ξ ∈ Icc 0 L, δ.val 0 ξ = 0) (hTT : ∀ ξ ∈ Icc 0 L, δ.val T ξ = 0) :
    pair c₂ T L u.toRTrial δ =
      -(∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, (u.dtt τ ξ - c₂ * u.dxx τ ξ) * δ.val τ ξ) -
        c₂ * ∫ τ in (0:ℝ)..T, (u.dx τ L * δ.val τ L - u.dx τ 0 * δ.val τ 0) := by
  have c_tt : ContinuousOn (Function.uncurry fun τ ξ => u.dt τ ξ * δ.dt τ ξ) (Box T L) :=
    u.cont_dt.mul δ.cont_dt
  have c_xx : ContinuousOn (Function.uncurry fun τ ξ => c₂ * (u.dx τ ξ * δ.dx τ ξ)) (Box T L) :=
    continuousOn_const.mul (u.cont_dx.mul δ.cont_dx)
  have c_a : ContinuousOn (Function.uncurry fun τ ξ => u.dtt τ ξ * δ.val τ ξ) (Box T L) :=
    u.cont_dtt.mul δ.cont_val
  have c_b : ContinuousOn (Function.uncurry fun τ ξ => c₂ * (u.dxx τ ξ * δ.val τ ξ)) (Box T L) :=
    continuousOn_const.mul (u.cont_dxx.mul δ.cont_val)
  have ibp_t : ∀ ξ ∈ Icc 0 L, ∫ τ in (0:ℝ)..T, u.dt τ ξ * δ.dt τ ξ =
      -∫ τ in (0:ℝ)..T, u.dtt τ ξ * δ.val τ ξ := by
    intro ξ hξ
    have := ibp_slice hT (u := fun t => u.dt t ξ) (v := fun t => δ.val t ξ)
      (u' := fun t => u.dtt t ξ) (v' := fun t => δ.dt t ξ)
      (fun t ht => u.has_dtt t ht ξ hξ) (fun t ht => δ.has_dt t ht ξ hξ)
      (slice_t u.cont_dtt hξ) (slice_t δ.cont_dt hξ)
    rw [this, h0 ξ hξ, hTT ξ hξ]
    ring
  have ibp_x : ∀ τ ∈ Icc 0 T, ∫ ξ in (0:ℝ)..L, u.dx τ ξ * δ.dx τ ξ =
      (u.dx τ L * δ.val τ L - u.dx τ 0 * δ.val τ 0) - ∫ ξ in (0:ℝ)..L, u.dxx τ ξ * δ.val τ ξ := by
    intro τ hτ
    exact ibp_slice hL (u := fun x => u.dx τ x) (v := fun x => δ.val τ x)
      (u' := fun x => u.dxx τ x) (v' := fun x => δ.dx τ x)
      (fun x hx => u.has_dxx τ hτ x hx) (fun x hx => δ.has_dx τ hτ x hx)
      (slice_x u.cont_dxx hτ) (slice_x δ.cont_dx hτ)
  have hbd : ContinuousOn (fun τ => u.dx τ L * δ.val τ L - u.dx τ 0 * δ.val τ 0) (Icc 0 T) :=
    ((slice_t u.cont_dx ⟨hL, le_rfl⟩).mul (slice_t δ.cont_val ⟨hL, le_rfl⟩)).sub
      ((slice_t u.cont_dx ⟨le_rfl, hL⟩).mul (slice_t δ.cont_val ⟨le_rfl, hL⟩))
  unfold pair
  rw [iint_sub_on hT hL c_tt c_xx]
  have e1 : ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, u.dt τ ξ * δ.dt τ ξ =
      -∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, u.dtt τ ξ * δ.val τ ξ := by
    rw [iint_swap_on hT hL c_tt, iint_swap_on hT hL c_a, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun ξ hξ => ?_)
    rw [uIcc_of_le hL] at hξ
    exact ibp_t ξ hξ
  have e2 : ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, c₂ * (u.dx τ ξ * δ.dx τ ξ) =
      c₂ * (∫ τ in (0:ℝ)..T, (u.dx τ L * δ.val τ L - u.dx τ 0 * δ.val τ 0)) -
        ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, c₂ * (u.dxx τ ξ * δ.val τ ξ) := by
    have hin : ∀ τ ∈ Icc 0 T, ∫ ξ in (0:ℝ)..L, c₂ * (u.dx τ ξ * δ.dx τ ξ) =
        c₂ * (u.dx τ L * δ.val τ L - u.dx τ 0 * δ.val τ 0) -
          ∫ ξ in (0:ℝ)..L, c₂ * (u.dxx τ ξ * δ.val τ ξ) := by
      intro τ hτ
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ibp_x τ hτ]
      ring
    rw [intervalIntegral.integral_congr (g := fun τ => c₂ * (u.dx τ L * δ.val τ L - u.dx τ 0 * δ.val τ 0) -
        ∫ ξ in (0:ℝ)..L, c₂ * (u.dxx τ ξ * δ.val τ ξ))
      (fun τ hτ => by rw [uIcc_of_le hT] at hτ; exact hin τ hτ)]
    rw [intervalIntegral.integral_sub
      (intInt_of_cont hT (f := fun τ => c₂ * (u.dx τ L * δ.val τ L - u.dx τ 0 * δ.val τ 0))
        (continuousOn_const.mul hbd))
      (intInt_of_cont hT (cont_inner_on hT hL c_b)), intervalIntegral.integral_const_mul]
  rw [e1, e2]
  have hsplit : ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, (u.dtt τ ξ - c₂ * u.dxx τ ξ) * δ.val τ ξ =
      (∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, u.dtt τ ξ * δ.val τ ξ) -
        ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, c₂ * (u.dxx τ ξ * δ.val τ ξ) := by
    rw [← iint_sub_on hT hL c_a c_b]
    refine iint_congr hT hL (fun τ _ ξ _ => ?_)
    ring
  rw [hsplit]
  ring

/-- First variation for a variation vanishing at the two clock ends only, with the spatial boundary term. -/
theorem first_variation_bdry (c₁ c₂ : ℝ) (u : RField T L) (δ : RTrial T L)
    (h0 : ∀ ξ ∈ Icc 0 L, δ.val 0 ξ = 0) (hTT : ∀ ξ ∈ Icc 0 L, δ.val T ξ = 0) :
    HasDerivAt (fun ε => act c₁ c₂ T L (u.toRTrial.addSmul δ ε))
      (-c₁ * (∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, (u.dtt τ ξ - c₂ * u.dxx τ ξ) * δ.val τ ξ) -
        c₁ * c₂ * ∫ τ in (0:ℝ)..T, (u.dx τ L * δ.val τ L - u.dx τ 0 * δ.val τ 0)) 0 := by
  have h := hasDerivAt_act_addSmul hT hL c₁ c₂ u.toRTrial δ
  rw [pair_eq_bdry hT hL c₂ u δ h0 hTT] at h
  convert h using 1
  ring

/-- **First variation on the closed rectangle.** `d/dε S[u + ε δ] |₀ = −c₁ ∫∫ (u_ττ − c₂ u_ξξ) δ`. -/
theorem first_variation (c₁ c₂ : ℝ) (u : RField T L) (δ : RTrial T L)
    (h0 : ∀ ξ ∈ Icc 0 L, δ.val 0 ξ = 0) (hTT : ∀ ξ ∈ Icc 0 L, δ.val T ξ = 0)
    (ha : ∀ τ ∈ Icc 0 T, δ.val τ 0 = 0) (hb : ∀ τ ∈ Icc 0 T, δ.val τ L = 0) :
    HasDerivAt (fun ε => act c₁ c₂ T L (u.toRTrial.addSmul δ ε))
      (-c₁ * ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, (u.dtt τ ξ - c₂ * u.dxx τ ξ) * δ.val τ ξ) 0 := by
  have h := hasDerivAt_act_addSmul hT hL c₁ c₂ u.toRTrial δ
  rw [pair_eq_interior hT hL c₂ u δ h0 hTT ha hb] at h
  convert h using 1
  ring

end Variation

/-- **Euler equation on the closed rectangle.** If the action is stationary along every product variation
`φ(τ)ψ(ξ)` of two `C^∞` functions vanishing at both clock ends and both spatial ends, then
`u_ττ = c₂ u_ξξ` on the closed rectangle. -/
lemma not_mem_Ioo_left {p q t : ℝ} (h : t ≤ p) : t ∉ Ioo p q := fun h' => absurd h'.1 (not_lt.2 h)
lemma not_mem_Ioo_right {p q t : ℝ} (h : q ≤ t) : t ∉ Ioo p q := fun h' => absurd h'.2 (not_lt.2 h)

/-- The stationarity hypothesis of `euler`. -/
def Stationary (c₁ c₂ T L : ℝ) (u : RField T L) : Prop :=
  ∀ (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ),
    φ 0 = 0 → φ T = 0 → ψ 0 = 0 → ψ L = 0 →
    HasDerivAt (fun ε => act c₁ c₂ T L
      (u.toRTrial.addSmul (prodR T L φ ψ (c1_of_smooth hφ) (c1_of_smooth hψ)) ε)) 0 0

lemma euler_pairing (hT0 : 0 ≤ T) (hL0 : 0 ≤ L) (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (u : RField T L)
    (hstat : Stationary c₁ c₂ T L u) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hqT : q < T)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ψ 0 = 0) (hψL : ψ L = 0) :
    ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L, (u.dtt τ ξ - c₂ * u.dxx τ ξ) * (bump p q τ * ψ ξ) = 0 := by
  have hφ0 : bump p q 0 = 0 := bump_eq_zero hpq.le (not_mem_Ioo_left hp.le)
  have hφT : bump p q T = 0 := bump_eq_zero hpq.le (not_mem_Ioo_right hqT.le)
  have hv := first_variation hT0 hL0 c₁ c₂ u
    (prodR T L (bump p q) ψ (c1_of_smooth (bump_smooth p q)) (c1_of_smooth hψ))
    (fun ξ _ => by show bump p q 0 * ψ ξ = 0; rw [hφ0]; ring)
    (fun ξ _ => by show bump p q T * ψ ξ = 0; rw [hφT]; ring)
    (fun τ _ => by show bump p q τ * ψ 0 = 0; rw [hψ0]; ring)
    (fun τ _ => by show bump p q τ * ψ L = 0; rw [hψL]; ring)
  have h0 := (hstat (bump p q) ψ (bump_smooth p q) hψ hφ0 hφT hψ0 hψL).unique hv
  rcases mul_eq_zero.1 h0.symm with h | h
  · exact absurd (neg_eq_zero.1 h) hc₁
  · exact h

/-- **Euler equation on the closed rectangle.** If the action is stationary along every product variation
`φ(τ)ψ(ξ)` of two `C^∞` functions vanishing at both clock ends and both spatial ends, then
`u_ττ = c₂ u_ξξ` on the closed rectangle. -/
theorem euler (hT : 0 < T) (hL : 0 < L) (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (u : RField T L)
    (hstat : Stationary c₁ c₂ T L u) :
    ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, u.dtt τ ξ = c₂ * u.dxx τ ξ := by
  have hT0 := hT.le
  have hL0 := hL.le
  have hg : ContinuousOn (Function.uncurry fun τ ξ => u.dtt τ ξ - c₂ * u.dxx τ ξ) (Box T L) :=
    u.cont_dtt.sub (continuousOn_const.mul u.cont_dxx)
  have hsup : ∀ ξ₀ ρ : ℝ, 0 < ρ → ρ < 1 → 0 < ξ₀ - ρ → ξ₀ + ρ < L →
      ∃ ψ, ContDiff ℝ 1 ψ ∧ (ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ ψ L = 0) ∧
        Localized 0 L (ξ₀ - ρ) (ξ₀ + ρ) ψ := by
    intro ξ₀ ρ hρ _ h3 h4
    refine ⟨bump (ξ₀ - ρ) (ξ₀ + ρ), bump_contDiff _ _,
      ⟨bump_smooth _ _, bump_eq_zero (by linarith) (not_mem_Ioo_left h3.le),
        bump_eq_zero (by linarith) (not_mem_Ioo_right h4.le)⟩,
      ⟨fun x _ => bump_nonneg _ _ _, fun x hx => bump_pos hx,
        fun x _ hx => bump_eq_zero (by linarith) hx⟩⟩
  have hpair : ∀ p q ψ, 0 < p → p < q → q < T → ContDiff ℝ 1 ψ →
      (ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ ψ L = 0) →
      ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L,
        cl hT0 hL0 (fun τ ξ => u.dtt τ ξ - c₂ * u.dxx τ ξ) τ ξ * (bump p q τ * ψ ξ) = 0 := by
    intro p q ψ hp hpq hqT _ hadm
    exact (iint_congr hT0 hL0 (fun τ hτ ξ hξ => by rw [cl_eq hT0 hL0 hτ hξ])).trans
      (euler_pairing hT0 hL0 c₁ c₂ hc₁ u hstat hp hpq hqT hadm.1 hadm.2.1 hadm.2.2)
  have key := eq_zero_of_pairings (cl_cont hT0 hL0 hg) (T := T) (a := 0) (b := L)
    (fun ψ => ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ ψ L = 0) one_pos hsup hpair
  -- the interior
  have hint : EqOn (Function.uncurry fun τ ξ => u.dtt τ ξ - c₂ * u.dxx τ ξ) (fun _ => (0:ℝ))
      (Ioo 0 T ×ˢ Ioo 0 L) := by
    rintro ⟨τ, ξ⟩ ⟨hτ, hξ⟩
    have := key τ hτ ξ hξ
    rwa [cl_eq hT0 hL0 (Ioo_subset_Icc_self hτ) (Ioo_subset_Icc_self hξ)] at this
  -- the closed rectangle, by continuity
  have hcl : Box T L ⊆ closure (Ioo 0 T ×ˢ Ioo 0 L) := by
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_Ioo hL.ne]
    exact subset_rfl
  have hall := hint.of_subset_closure hg continuousOn_const
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hcl
  intro τ hτ ξ hξ
  have := hall (show (τ, ξ) ∈ Box T L from ⟨hτ, hξ⟩)
  simp only [Function.uncurry_apply_pair] at this
  linarith

/-! ## The electric and flavour actions (Q241, F414-421) -/

/-- A variation vanishing on the four sides of the closed rectangle. -/
def Vanishes (δ : RTrial T L) : Prop :=
  (∀ ξ ∈ Icc 0 L, δ.val 0 ξ = 0) ∧ (∀ ξ ∈ Icc 0 L, δ.val T ξ = 0) ∧
    (∀ τ ∈ Icc 0 T, δ.val τ 0 = 0) ∧ (∀ τ ∈ Icc 0 T, δ.val τ L = 0)

/-- Q241: `S_Q = (α/2) ∫₀ᵀ dτ ∫₀ᴸ (|u̇|² − v²|u′|²) dξ`, the wave in the oriented value plane by its two
real components (the Q0 Form, UNTRACED). -/
noncomputable def actQ (α v T L : ℝ) (u₁ u₂ : RTrial T L) : ℝ :=
  α / 2 * ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L,
    ((u₁.dt τ ξ ^ 2 + u₂.dt τ ξ ^ 2) - v ^ 2 * (u₁.dx τ ξ ^ 2 + u₂.dx τ ξ ^ 2))

lemma actQ_eq (hT : 0 ≤ T) (hL : 0 ≤ L) (α v : ℝ) (u₁ u₂ : RTrial T L) :
    actQ α v T L u₁ u₂ = act α (v ^ 2) T L u₁ + act α (v ^ 2) T L u₂ := by
  have c1 : ContinuousOn (Function.uncurry fun τ ξ => u₁.dt τ ξ ^ 2 - v ^ 2 * u₁.dx τ ξ ^ 2) (Box T L) :=
    (u₁.cont_dt.pow 2).sub (continuousOn_const.mul (u₁.cont_dx.pow 2))
  have c2 : ContinuousOn (Function.uncurry fun τ ξ => u₂.dt τ ξ ^ 2 - v ^ 2 * u₂.dx τ ξ ^ 2) (Box T L) :=
    (u₂.cont_dt.pow 2).sub (continuousOn_const.mul (u₂.cont_dx.pow 2))
  unfold actQ act
  rw [← mul_add, ← iint_add_on hT hL c1 c2]
  congr 1
  exact iint_congr hT hL (fun τ _ ξ _ => by ring)

/-- Stationarity of `S_Q` along every smooth product variation of each component. -/
def StationaryQ (α v T L : ℝ) (u₁ u₂ : RField T L) : Prop :=
  ∀ (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ),
    φ 0 = 0 → φ T = 0 → ψ 0 = 0 → ψ L = 0 →
    HasDerivAt (fun ε => actQ α v T L
      (u₁.toRTrial.addSmul (prodR T L φ ψ (c1_of_smooth hφ) (c1_of_smooth hψ)) ε) u₂.toRTrial) 0 0 ∧
    HasDerivAt (fun ε => actQ α v T L u₁.toRTrial
      (u₂.toRTrial.addSmul (prodR T L φ ψ (c1_of_smooth hφ) (c1_of_smooth hψ)) ε)) 0 0

/-- F414-416: `S = (𝓘/2) ∫ (⟨u_τ,u_τ⟩ − v²⟨u_ξ,u_ξ⟩) dτ` with `⟨a,b⟩ = ∫ ab dμ`, `dμ = dξ/L` (F0 = I-fl
P1-P3, UNTRACED). -/
noncomputable def actF (I v T L : ℝ) (u : RTrial T L) : ℝ :=
  I / 2 * ∫ τ in (0:ℝ)..T, (1 / L * ∫ ξ in (0:ℝ)..L, (u.dt τ ξ ^ 2 - v ^ 2 * u.dx τ ξ ^ 2))

lemma actF_eq (I v : ℝ) (u : RTrial T L) : actF I v T L u = act (I / L) (v ^ 2) T L u := by
  unfold actF act
  rw [intervalIntegral.integral_const_mul]
  ring

/-! ## The electric circulation (Q248-252) -/

/-- Q248: `J_Q(τ) = α ∫₀ᴸ ε(u, u̇) dξ`, `ε(x, y) = x₁y₂ − x₂y₁`. -/
noncomputable def Jq (α L : ℝ) (u₁ u₂ : RTrial T L) (τ : ℝ) : ℝ :=
  α * ∫ ξ in (0:ℝ)..L, (u₁.val τ ξ * u₂.dt τ ξ - u₂.val τ ξ * u₁.dt τ ξ)

lemma Jq_cont (hT : 0 ≤ T) (hL : 0 ≤ L) (α : ℝ) (u₁ u₂ : RTrial T L) :
    ContinuousOn (Jq α L u₁ u₂) (Icc 0 T) :=
  continuousOn_const.mul (cont_inner_on hT hL
    ((u₁.cont_val.mul u₂.cont_dt).sub (u₂.cont_val.mul u₁.cont_dt)))

/-- `∫ ε(u, u″) = [ε(u, u′)]₀ᴸ` at a clock reading in `[0, T]`. -/
lemma int_eps_dxx (hL : 0 ≤ L) (u₁ u₂ : RField T L) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    ∫ ξ in (0:ℝ)..L, (u₁.val τ ξ * u₂.dxx τ ξ - u₂.val τ ξ * u₁.dxx τ ξ) =
      (u₁.val τ L * u₂.dx τ L - u₂.val τ L * u₁.dx τ L) -
        (u₁.val τ 0 * u₂.dx τ 0 - u₂.val τ 0 * u₁.dx τ 0) := by
  have i1 := ibp_slice hL (u := fun x => u₁.val τ x) (v := fun x => u₂.dx τ x)
    (u' := fun x => u₁.dx τ x) (v' := fun x => u₂.dxx τ x)
    (fun x hx => u₁.has_dx τ hτ x hx) (fun x hx => u₂.has_dxx τ hτ x hx)
    (slice_x u₁.cont_dx hτ) (slice_x u₂.cont_dxx hτ)
  have i2 := ibp_slice hL (u := fun x => u₂.val τ x) (v := fun x => u₁.dx τ x)
    (u' := fun x => u₂.dx τ x) (v' := fun x => u₁.dxx τ x)
    (fun x hx => u₂.has_dx τ hτ x hx) (fun x hx => u₁.has_dxx τ hτ x hx)
    (slice_x u₂.cont_dx hτ) (slice_x u₁.cont_dxx hτ)
  rw [intervalIntegral.integral_sub
    (intInt_of_cont hL (f := fun ξ => u₁.val τ ξ * u₂.dxx τ ξ)
      ((slice_x u₁.cont_val hτ).mul (slice_x u₂.cont_dxx hτ)))
    (intInt_of_cont hL (f := fun ξ => u₂.val τ ξ * u₁.dxx τ ξ)
      ((slice_x u₂.cont_val hτ).mul (slice_x u₁.cont_dxx hτ))), i1, i2]
  have hc : ∫ x in (0:ℝ)..L, u₂.dx τ x * u₁.dx τ x = ∫ x in (0:ℝ)..L, u₁.dx τ x * u₂.dx τ x := by
    congr 1; funext x; ring
  rw [hc]; ring

/-- The derivative of `J_Q` at an interior clock reading, for any two states with `u_ττ = v² u_ξξ`. -/
lemma Jq_hasDerivAt (hT : 0 ≤ T) (hL : 0 ≤ L) (α v : ℝ) (u₁ u₂ : RField T L)
    (hw : ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, u₁.dtt τ ξ = v ^ 2 * u₁.dxx τ ξ ∧ u₂.dtt τ ξ = v ^ 2 * u₂.dxx τ ξ)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 T) :
    HasDerivAt (Jq α L u₁.toRTrial u₂.toRTrial)
      (α * v ^ 2 * ∫ ξ in (0:ℝ)..L, (u₁.val τ ξ * u₂.dxx τ ξ - u₂.val τ ξ * u₁.dxx τ ξ)) τ := by
  have hF : ContinuousOn (Function.uncurry fun τ ξ => u₁.val τ ξ * u₂.dt τ ξ - u₂.val τ ξ * u₁.dt τ ξ)
      (Box T L) := (u₁.cont_val.mul u₂.cont_dt).sub (u₂.cont_val.mul u₁.cont_dt)
  have hF' : ContinuousOn (Function.uncurry fun τ ξ =>
      (u₁.dt τ ξ * u₂.dt τ ξ + u₁.val τ ξ * u₂.dtt τ ξ) -
        (u₂.dt τ ξ * u₁.dt τ ξ + u₂.val τ ξ * u₁.dtt τ ξ)) (Box T L) :=
    ((u₁.cont_dt.mul u₂.cont_dt).add (u₁.cont_val.mul u₂.cont_dtt)).sub
      ((u₂.cont_dt.mul u₁.cont_dt).add (u₂.cont_val.mul u₁.cont_dtt))
  have hd := hasDerivAt_int_on hL hF hF'
    (fun t ht ξ hξ => ((u₁.has_dt t ht ξ hξ).mul (u₂.has_dtt t ht ξ hξ)).sub
      ((u₂.has_dt t ht ξ hξ).mul (u₁.has_dtt t ht ξ hξ))) hτ
  have e : ∫ ξ in (0:ℝ)..L, ((u₁.dt τ ξ * u₂.dt τ ξ + u₁.val τ ξ * u₂.dtt τ ξ) -
        (u₂.dt τ ξ * u₁.dt τ ξ + u₂.val τ ξ * u₁.dtt τ ξ)) =
      v ^ 2 * ∫ ξ in (0:ℝ)..L, (u₁.val τ ξ * u₂.dxx τ ξ - u₂.val τ ξ * u₁.dxx τ ξ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun ξ hξ => ?_)
    rw [uIcc_of_le hL] at hξ
    rw [(hw τ (Ioo_subset_Icc_self hτ) ξ hξ).1, (hw τ (Ioo_subset_Icc_self hτ) ξ hξ).2]
    ring
  rw [e] at hd
  unfold Jq
  convert hd.const_mul α using 1
  ring

/-! ## The flavour modes (F422-437) -/

/-- `φ_n = √2 sin(nπξ/L)`, normalized in `dμ = dξ/L` (F428). -/
noncomputable def phi (L : ℝ) (n : ℕ) (ξ : ℝ) : ℝ := Real.sqrt 2 * Real.sin (n * Real.pi / L * ξ)

noncomputable def dphi (L : ℝ) (n : ℕ) (ξ : ℝ) : ℝ :=
  Real.sqrt 2 * (n * Real.pi / L) * Real.cos (n * Real.pi / L * ξ)

lemma phi_hasDerivAt (L : ℝ) (n : ℕ) (ξ : ℝ) : HasDerivAt (phi L n) (dphi L n ξ) ξ := by
  have := ((hasDerivAt_id' ξ).const_mul (n * Real.pi / L)).sin.const_mul (Real.sqrt 2)
  unfold phi dphi
  convert this using 1
  ring

lemma dphi_hasDerivAt (L : ℝ) (n : ℕ) (ξ : ℝ) :
    HasDerivAt (dphi L n) (-((n * Real.pi / L) ^ 2) * phi L n ξ) ξ := by
  have := ((hasDerivAt_id' ξ).const_mul (n * Real.pi / L)).cos.const_mul
    (Real.sqrt 2 * (n * Real.pi / L))
  unfold phi dphi
  convert this using 1
  ring

lemma phi_cont (L : ℝ) (n : ℕ) : Continuous (phi L n) := by unfold phi; fun_prop
lemma dphi_cont (L : ℝ) (n : ℕ) : Continuous (dphi L n) := by unfold dphi; fun_prop

lemma phi_zero (L : ℝ) (n : ℕ) : phi L n 0 = 0 := by simp [phi]

lemma phi_L (hL : 0 < L) (n : ℕ) : phi L n L = 0 := by
  unfold phi
  rw [show (n:ℝ) * Real.pi / L * L = n * Real.pi by field_simp, Real.sin_nat_mul_pi, mul_zero]

/-- `ω_n = nπv/L` (F429). -/
noncomputable def om (v L : ℝ) (n : ℕ) : ℝ := n * Real.pi * v / L

/-- F431: `q_n = ⟨u, φ_n⟩`. -/
noncomputable def qn (L : ℝ) (u : RTrial T L) (n : ℕ) (τ : ℝ) : ℝ :=
  1 / L * ∫ ξ in (0:ℝ)..L, u.val τ ξ * phi L n ξ

/-- F431: `r_n = ⟨u_τ, φ_n⟩`. -/
noncomputable def rn (L : ℝ) (u : RTrial T L) (n : ℕ) (τ : ℝ) : ℝ :=
  1 / L * ∫ ξ in (0:ℝ)..L, u.dt τ ξ * phi L n ξ

/-- F435: `E_n = (𝓘/2)(r_n² + ω_n² q_n²)`. -/
noncomputable def En (I v L : ℝ) (u : RTrial T L) (n : ℕ) (τ : ℝ) : ℝ :=
  I / 2 * (rn L u n τ ^ 2 + om v L n ^ 2 * qn L u n τ ^ 2)

lemma qn_cont (hT : 0 ≤ T) (hL : 0 ≤ L) (u : RTrial T L) (n : ℕ) : ContinuousOn (qn L u n) (Icc 0 T) :=
  continuousOn_const.mul (cont_inner_on hT hL (u.cont_val.mul
    ((phi_cont L n).comp continuous_snd).continuousOn))

lemma rn_cont (hT : 0 ≤ T) (hL : 0 ≤ L) (u : RTrial T L) (n : ℕ) : ContinuousOn (rn L u n) (Icc 0 T) :=
  continuousOn_const.mul (cont_inner_on hT hL (u.cont_dt.mul
    ((phi_cont L n).comp continuous_snd).continuousOn))

lemma En_cont (hT : 0 ≤ T) (hL : 0 ≤ L) (I v : ℝ) (u : RTrial T L) (n : ℕ) :
    ContinuousOn (En I v L u n) (Icc 0 T) :=
  continuousOn_const.mul (((rn_cont hT hL u n).pow 2).add
    (continuousOn_const.mul ((qn_cont hT hL u n).pow 2)))

lemma qn_hasDerivAt (hL : 0 ≤ L) (u : RTrial T L) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Ioo 0 T) :
    HasDerivAt (qn L u n) (rn L u n τ) τ := by
  have hd := hasDerivAt_int_on hL (F := fun τ ξ => u.val τ ξ * phi L n ξ)
    (F' := fun τ ξ => u.dt τ ξ * phi L n ξ)
    (u.cont_val.mul ((phi_cont L n).comp continuous_snd).continuousOn)
    (u.cont_dt.mul ((phi_cont L n).comp continuous_snd).continuousOn)
    (fun t ht ξ hξ => (u.has_dt t ht ξ hξ).mul_const (phi L n ξ)) hτ
  exact hd.const_mul (1 / L)

/-- `∫ u_ξξ φ_n = −(nπ/L)² ∫ u φ_n` for fixed ends (two integrations by parts). -/
lemma int_dxx_phi (hL : 0 < L) (u : RField T L) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    (h0 : u.val τ 0 = 0) (hLL : u.val τ L = 0) :
    ∫ ξ in (0:ℝ)..L, u.dxx τ ξ * phi L n ξ =
      -((n * Real.pi / L) ^ 2) * ∫ ξ in (0:ℝ)..L, u.val τ ξ * phi L n ξ := by
  have i1 := ibp_slice hL.le (u := phi L n) (v := fun x => u.dx τ x) (u' := dphi L n)
    (v' := fun x => u.dxx τ x) (fun x _ => (phi_hasDerivAt L n x).hasDerivWithinAt)
    (fun x hx => u.has_dxx τ hτ x hx) (dphi_cont L n).continuousOn (slice_x u.cont_dxx hτ)
  have i2 := ibp_slice hL.le (u := dphi L n) (v := fun x => u.val τ x)
    (u' := fun x => -((n * Real.pi / L) ^ 2) * phi L n x)
    (v' := fun x => u.dx τ x) (fun x _ => (dphi_hasDerivAt L n x).hasDerivWithinAt)
    (fun x hx => u.has_dx τ hτ x hx) (continuousOn_const.mul (phi_cont L n).continuousOn)
    (slice_x u.cont_dx hτ)
  rw [phi_zero, phi_L hL, h0, hLL] at *
  have e1 : ∫ ξ in (0:ℝ)..L, u.dxx τ ξ * phi L n ξ = ∫ ξ in (0:ℝ)..L, phi L n ξ * u.dxx τ ξ := by
    congr 1; funext ξ; ring
  have e2 : ∫ ξ in (0:ℝ)..L, dphi L n ξ * u.dx τ ξ = ∫ ξ in (0:ℝ)..L, u.dx τ ξ * dphi L n ξ := by
    congr 1; funext ξ; ring
  have e3 : ∫ ξ in (0:ℝ)..L, -((n * Real.pi / L) ^ 2) * phi L n ξ * u.val τ ξ =
      -((n * Real.pi / L) ^ 2) * ∫ ξ in (0:ℝ)..L, u.val τ ξ * phi L n ξ := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext ξ; ring
  rw [e1, i1]
  have e4 : ∫ ξ in (0:ℝ)..L, dphi L n ξ * u.dx τ ξ =
      -((n * Real.pi / L) ^ 2) * -∫ ξ in (0:ℝ)..L, u.val τ ξ * phi L n ξ := by
    rw [i2, e3]; ring
  rw [e4]
  ring

lemma rn_hasDerivAt (hL : 0 < L) (v : ℝ) (u : RField T L)
    (hw : ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, u.dtt τ ξ = v ^ 2 * u.dxx τ ξ)
    (hends : ∀ τ ∈ Icc 0 T, u.val τ 0 = 0 ∧ u.val τ L = 0) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Ioo 0 T) :
    HasDerivAt (rn L u.toRTrial n) (-(om v L n) ^ 2 * qn L u.toRTrial n τ) τ := by
  have hd := hasDerivAt_int_on hL.le (F := fun τ ξ => u.dt τ ξ * phi L n ξ)
    (F' := fun τ ξ => u.dtt τ ξ * phi L n ξ)
    (u.cont_dt.mul ((phi_cont L n).comp continuous_snd).continuousOn)
    (u.cont_dtt.mul ((phi_cont L n).comp continuous_snd).continuousOn)
    (fun t ht ξ hξ => (u.has_dtt t ht ξ hξ).mul_const (phi L n ξ)) hτ
  have hτ' := Ioo_subset_Icc_self hτ
  have e : ∫ ξ in (0:ℝ)..L, u.dtt τ ξ * phi L n ξ = v ^ 2 * ∫ ξ in (0:ℝ)..L, u.dxx τ ξ * phi L n ξ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun ξ hξ => ?_)
    rw [uIcc_of_le hL.le] at hξ
    rw [hw τ hτ' ξ hξ]; ring
  rw [e, int_dxx_phi hL u n hτ' (hends τ hτ').1 (hends τ hτ').2] at hd
  unfold rn qn
  convert hd.const_mul (1 / L) using 1
  unfold om
  field_simp

/-- The modal equations and the constant modal energy of every mode (F431-437). -/
lemma modal_laws (hT : 0 < T) (hL : 0 < L) (I v : ℝ) (u : RField T L)
    (hw : ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, u.dtt τ ξ = v ^ 2 * u.dxx τ ξ)
    (hends : ∀ τ ∈ Icc 0 T, u.val τ 0 = 0 ∧ u.val τ L = 0) (n : ℕ) :
    (∀ τ ∈ Ioo 0 T, HasDerivAt (qn L u.toRTrial n) (rn L u.toRTrial n τ) τ ∧
      HasDerivAt (rn L u.toRTrial n) (-(om v L n) ^ 2 * qn L u.toRTrial n τ) τ ∧
      HasDerivAt (En I v L u.toRTrial n)
        (I * rn L u.toRTrial n τ * (-(om v L n) ^ 2 * qn L u.toRTrial n τ +
          om v L n ^ 2 * qn L u.toRTrial n τ)) τ) ∧
    ∀ τ ∈ Icc 0 T, En I v L u.toRTrial n τ = En I v L u.toRTrial n 0 := by
  have hder : ∀ τ ∈ Ioo 0 T, HasDerivAt (En I v L u.toRTrial n)
      (I * rn L u.toRTrial n τ * (-(om v L n) ^ 2 * qn L u.toRTrial n τ +
        om v L n ^ 2 * qn L u.toRTrial n τ)) τ := by
    intro τ hτ
    have hq := qn_hasDerivAt hL.le u.toRTrial n hτ
    have hr := rn_hasDerivAt hL v u hw hends n hτ
    have := ((hr.pow 2).add ((hq.pow 2).const_mul (om v L n ^ 2))).const_mul (I / 2)
    unfold En
    convert this using 1
    simp only [Nat.cast_ofNat]
    ring
  refine ⟨fun τ hτ => ⟨qn_hasDerivAt hL.le u.toRTrial n hτ, rn_hasDerivAt hL v u hw hends n hτ,
    hder τ hτ⟩, ?_⟩
  refine const_of_deriv_zero (En_cont hT.le hL.le I v u.toRTrial n) (fun τ hτ => ?_)
  have := hder τ hτ
  rwa [show I * rn L u.toRTrial n τ * (-(om v L n) ^ 2 * qn L u.toRTrial n τ +
    om v L n ^ 2 * qn L u.toRTrial n τ) = 0 by ring] at this

/-! ## The reflected interval (F560) -/

lemma refl_cont : Continuous fun z : ℝ × ℝ => (z.1, L - z.2) :=
  continuous_fst.prodMk (continuous_const.sub continuous_snd)

lemma refl_maps : MapsTo (fun z : ℝ × ℝ => (z.1, L - z.2)) (Box T L) (Box T L) := by
  intro z hz
  simp only [Box, mem_prod, mem_Icc] at hz ⊢
  exact ⟨hz.1, by linarith [hz.2.2], by linarith [hz.2.1]⟩

/-- Reflection of the interval, `ξ ↦ L − ξ`. -/
def RField.reflect (u : RField T L) : RField T L where
  val τ ξ := u.val τ (L - ξ)
  dt τ ξ := u.dt τ (L - ξ)
  dx τ ξ := -u.dx τ (L - ξ)
  dtt τ ξ := u.dtt τ (L - ξ)
  dxx τ ξ := u.dxx τ (L - ξ)
  has_dt τ hτ ξ hξ := u.has_dt τ hτ (L - ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  has_dx τ hτ ξ hξ := by
    have hm : MapsTo (fun x => L - x) (Icc 0 L) (Icc 0 L) :=
      fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hin : HasDerivWithinAt (fun x => L - x) (-1) (Icc 0 L) ξ :=
      ((hasDerivAt_id ξ).const_sub L).hasDerivWithinAt
    have := (u.has_dx τ hτ (L - ξ) (hm hξ)).comp ξ hin hm
    exact this.congr_deriv (by ring)
  has_dtt τ hτ ξ hξ := u.has_dtt τ hτ (L - ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  has_dxx τ hτ ξ hξ := by
    have hm : MapsTo (fun x => L - x) (Icc 0 L) (Icc 0 L) :=
      fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hin : HasDerivWithinAt (fun x => L - x) (-1) (Icc 0 L) ξ :=
      ((hasDerivAt_id ξ).const_sub L).hasDerivWithinAt
    have := ((u.has_dxx τ hτ (L - ξ) (hm hξ)).comp ξ hin hm).neg
    exact this.congr_deriv (by ring)
  cont_val := u.cont_val.comp (refl_cont (L := L)).continuousOn refl_maps
  cont_dt := u.cont_dt.comp (refl_cont (L := L)).continuousOn refl_maps
  cont_dx := (u.cont_dx.comp (refl_cont (L := L)).continuousOn refl_maps).neg
  cont_dtt := u.cont_dtt.comp (refl_cont (L := L)).continuousOn refl_maps
  cont_dxx := u.cont_dxx.comp (refl_cont (L := L)).continuousOn refl_maps

lemma phi_reflect (hL : 0 < L) (n : ℕ) (ξ : ℝ) : phi L n (L - ξ) = (-1) ^ (n + 1) * phi L n ξ := by
  unfold phi
  rw [Patterns.Analysis.Flavour.reflection_sign hL n ξ]
  ring

lemma int_reflect (hL : 0 < L) (F : ℝ → ℝ) (n : ℕ) :
    ∫ ξ in (0:ℝ)..L, F (L - ξ) * phi L n ξ = (-1) ^ (n + 1) * ∫ ξ in (0:ℝ)..L, F ξ * phi L n ξ := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := L)
    (fun y => F y * phi L n (L - y)) L
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  rw [h, ← intervalIntegral.integral_const_mul]
  congr 1; funext y
  rw [phi_reflect hL]; ring

lemma qn_reflect (hL : 0 < L) (u : RField T L) (n : ℕ) (τ : ℝ) :
    qn L u.reflect.toRTrial n τ = (-1) ^ (n + 1) * qn L u.toRTrial n τ := by
  unfold qn
  rw [show (∫ ξ in (0:ℝ)..L, u.reflect.val τ ξ * phi L n ξ) =
    ∫ ξ in (0:ℝ)..L, (fun y => u.val τ y) (L - ξ) * phi L n ξ from rfl, int_reflect hL]
  ring

lemma rn_reflect (hL : 0 < L) (u : RField T L) (n : ℕ) (τ : ℝ) :
    rn L u.reflect.toRTrial n τ = (-1) ^ (n + 1) * rn L u.toRTrial n τ := by
  unfold rn
  rw [show (∫ ξ in (0:ℝ)..L, u.reflect.dt τ ξ * phi L n ξ) =
    ∫ ξ in (0:ℝ)..L, (fun y => u.dt τ y) (L - ξ) * phi L n ξ from rfl, int_reflect hL]
  ring

/-- F466: `z_n = √(𝓘/2)(ω_n q_n + i r_n)`. -/
noncomputable def zq (I v L : ℝ) (u : RTrial T L) (n : ℕ) (τ : ℝ) : ℂ :=
  (Real.sqrt (I / 2) : ℂ) * (((om v L n * qn L u n τ : ℝ) : ℂ) + Complex.I * ((rn L u n τ : ℝ) : ℂ))

/-- F560: `C = Re(z₁² z̄₂)`. -/
noncomputable def Cw (I v L : ℝ) (u : RTrial T L) (τ : ℝ) : ℝ :=
  (zq I v L u 1 τ ^ 2 * starRingEnd ℂ (zq I v L u 2 τ)).re

lemma Cw_eq (I v L : ℝ) (u : RTrial T L) (τ : ℝ) :
    Cw I v L u τ = Real.sqrt (I / 2) ^ 3 *
      ((om v L 1 ^ 2 * qn L u 1 τ ^ 2 - rn L u 1 τ ^ 2) * (om v L 2 * qn L u 2 τ) +
        2 * (om v L 1 * qn L u 1 τ) * rn L u 1 τ * rn L u 2 τ) := by
  unfold Cw zq
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, map_mul, map_add,
    Complex.conj_ofReal, Complex.conj_I, Complex.neg_re, Complex.neg_im]
  ring

lemma om_two (v L : ℝ) : om v L 2 = 2 * om v L 1 := by unfold om; push_cast; ring

/-- F560: `C = Re(z₁² z̄₂)` is constant in free motion, because `ω₂ = 2ω₁`. -/
lemma Cw_const (hT : 0 < T) (hL : 0 < L) (I v : ℝ) (u : RField T L)
    (hw : ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, u.dtt τ ξ = v ^ 2 * u.dxx τ ξ)
    (hends : ∀ τ ∈ Icc 0 T, u.val τ 0 = 0 ∧ u.val τ L = 0) :
    ∀ τ ∈ Icc 0 T, Cw I v L u.toRTrial τ = Cw I v L u.toRTrial 0 := by
  have hfun : Cw I v L u.toRTrial = fun τ => Real.sqrt (I / 2) ^ 3 *
      ((om v L 1 ^ 2 * qn L u.toRTrial 1 τ ^ 2 - rn L u.toRTrial 1 τ ^ 2) *
          (om v L 2 * qn L u.toRTrial 2 τ) +
        2 * (om v L 1 * qn L u.toRTrial 1 τ) * rn L u.toRTrial 1 τ * rn L u.toRTrial 2 τ) :=
    funext (Cw_eq I v L u.toRTrial)
  rw [hfun]
  refine const_of_deriv_zero ?_ (fun τ hτ => ?_)
  · have q1 := qn_cont hT.le hL.le u.toRTrial 1
    have q2 := qn_cont hT.le hL.le u.toRTrial 2
    have r1 := rn_cont hT.le hL.le u.toRTrial 1
    have r2 := rn_cont hT.le hL.le u.toRTrial 2
    exact continuousOn_const.mul ((((continuousOn_const.mul (q1.pow 2)).sub (r1.pow 2)).mul
      (continuousOn_const.mul q2)).add (((continuousOn_const.mul (continuousOn_const.mul q1)).mul r1).mul r2))
  · have hq1 := qn_hasDerivAt hL.le u.toRTrial 1 hτ
    have hq2 := qn_hasDerivAt hL.le u.toRTrial 2 hτ
    have hr1 := rn_hasDerivAt hL v u hw hends 1 hτ
    have hr2 := rn_hasDerivAt hL v u hw hends 2 hτ
    have := ((((hq1.pow 2).const_mul (om v L 1 ^ 2)).sub (hr1.pow 2)).mul (hq2.const_mul (om v L 2))).add
      ((((hq1.const_mul (om v L 1)).const_mul 2).mul hr1).mul hr2)
    have h := this.const_mul (Real.sqrt (I / 2) ^ 3)
    convert h using 1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    rw [om_two]
    ring

lemma copy_cont (k : ℝ) : Continuous fun z : ℝ × ℝ => (z.1, k * z.2) :=
  continuous_fst.prodMk (continuous_const.mul continuous_snd)

lemma copy_maps {L' k : ℝ} (hk : MapsTo (fun ξ => k * ξ) (Icc 0 L') (Icc 0 L)) :
    MapsTo (fun z : ℝ × ℝ => (z.1, k * z.2)) (Box T L') (Box T L) := by
  intro z hz
  simp only [Box, mem_prod] at hz ⊢
  exact ⟨hz.1, hk hz.2⟩

/-- The rescaled copy `(τ, ξ) ↦ c u(τ, kξ)` on `[0, L']`, where `ξ ↦ kξ` maps `[0, L']` into `[0, L]`. -/
def RField.copy (u : RField T L) (L' k c : ℝ) (hk : MapsTo (fun ξ => k * ξ) (Icc 0 L') (Icc 0 L)) :
    RField T L' where
  val τ ξ := c * u.val τ (k * ξ)
  dt τ ξ := c * u.dt τ (k * ξ)
  dx τ ξ := c * (u.dx τ (k * ξ) * k)
  dtt τ ξ := c * u.dtt τ (k * ξ)
  dxx τ ξ := c * (u.dxx τ (k * ξ) * k * k)
  has_dt τ hτ ξ hξ := (u.has_dt τ hτ _ (hk hξ)).const_mul c
  has_dx τ hτ ξ hξ := by
    have := ((u.has_dx τ hτ _ (hk hξ)).comp ξ ((hasDerivAt_id' ξ).const_mul k).hasDerivWithinAt
      hk).const_mul c
    exact this.congr_deriv (by ring)
  has_dtt τ hτ ξ hξ := (u.has_dtt τ hτ _ (hk hξ)).const_mul c
  has_dxx τ hτ ξ hξ := by
    have := (((u.has_dxx τ hτ _ (hk hξ)).comp ξ ((hasDerivAt_id' ξ).const_mul k).hasDerivWithinAt
      hk).mul_const k).const_mul c
    exact this.congr_deriv (by ring)
  cont_val := continuousOn_const.mul (u.cont_val.comp (copy_cont k).continuousOn (copy_maps hk))
  cont_dt := continuousOn_const.mul (u.cont_dt.comp (copy_cont k).continuousOn (copy_maps hk))
  cont_dx := continuousOn_const.mul ((u.cont_dx.comp (copy_cont k).continuousOn (copy_maps hk)).mul
    continuousOn_const)
  cont_dtt := continuousOn_const.mul (u.cont_dtt.comp (copy_cont k).continuousOn (copy_maps hk))
  cont_dxx := continuousOn_const.mul (((u.cont_dxx.comp (copy_cont k).continuousOn (copy_maps hk)).mul
    continuousOn_const).mul continuousOn_const)

end Pilot.R.Rect

open Pilot.R.Rect

/-! ## The faithful statements and their closures -/

/-- **Faithful statement of `Q.VAR.euler`** (Q241-246). Source, Q244-246: "Variation with fixed spatial ends
and time endpoints gives the interior variation `−α∫(ü − v²u″)·δu dξ dτ_Q`. Hence `ü = v²u″` and `π = αu̇`."
The state is given on the closed rectangle `[0, T] × [0, L]` only (`RField`), the action is the stated Form
`S_Q` (Q0, **UNTRACED**), and the variation vanishes on the four sides. Audit (LEAN-3, M): "First variation and
Euler equation proved for Trial/Field functions C1/C2 on all of RxR; source: smooth states on [0,T]x[0,L]. No
Targets goal for the extension. Content of the claim unchanged." Here the state is not extended. -/
def Pilot.Faithful.Q_VAR_euler : Prop :=
  ∀ (α v T L : ℝ), 0 < T → 0 < L → ∀ (u₁ u₂ : RField T L),
    (∀ δ₁ δ₂ : RTrial T L, Vanishes δ₁ → Vanishes δ₂ →
      HasDerivAt (fun ε => actQ α v T L (u₁.toRTrial.addSmul δ₁ ε) (u₂.toRTrial.addSmul δ₂ ε))
        (-α * ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L,
          ((u₁.dtt τ ξ - v ^ 2 * u₁.dxx τ ξ) * δ₁.val τ ξ +
            (u₂.dtt τ ξ - v ^ 2 * u₂.dxx τ ξ) * δ₂.val τ ξ)) 0) ∧
    (α ≠ 0 → StationaryQ α v T L u₁ u₂ →
      ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L,
        u₁.dtt τ ξ = v ^ 2 * u₁.dxx τ ξ ∧ u₂.dtt τ ξ = v ^ 2 * u₂.dxx τ ξ) ∧
    (∀ a₁ a₂ b₁ b₂ : ℝ,
      HasDerivAt (fun w => α / 2 * ((w ^ 2 + a₂ ^ 2) - v ^ 2 * (b₁ ^ 2 + b₂ ^ 2))) (α * a₁) a₁ ∧
      HasDerivAt (fun w => α / 2 * ((a₁ ^ 2 + w ^ 2) - v ^ 2 * (b₁ ^ 2 + b₂ ^ 2))) (α * a₂) a₂)

theorem Pilot.Closed.Q_VAR_euler : Pilot.Faithful.Q_VAR_euler := by
  intro α v T L hT hL u₁ u₂
  refine ⟨fun δ₁ δ₂ h₁ h₂ => ?_, fun hα hstat => ?_, fun a₁ a₂ b₁ b₂ => ⟨?_, ?_⟩⟩
  · have d1 := first_variation hT.le hL.le α (v ^ 2) u₁ δ₁ h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
    have d2 := first_variation hT.le hL.le α (v ^ 2) u₂ δ₂ h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2
    have hf : (fun ε => actQ α v T L (u₁.toRTrial.addSmul δ₁ ε) (u₂.toRTrial.addSmul δ₂ ε)) =
        fun ε => act α (v ^ 2) T L (u₁.toRTrial.addSmul δ₁ ε) + act α (v ^ 2) T L (u₂.toRTrial.addSmul δ₂ ε) :=
      funext fun ε => actQ_eq hT.le hL.le α v _ _
    rw [hf]
    have c1 : ContinuousOn (Function.uncurry fun τ ξ => (u₁.dtt τ ξ - v ^ 2 * u₁.dxx τ ξ) * δ₁.val τ ξ)
        (Box T L) := (u₁.cont_dtt.sub (continuousOn_const.mul u₁.cont_dxx)).mul δ₁.cont_val
    have c2 : ContinuousOn (Function.uncurry fun τ ξ => (u₂.dtt τ ξ - v ^ 2 * u₂.dxx τ ξ) * δ₂.val τ ξ)
        (Box T L) := (u₂.cont_dtt.sub (continuousOn_const.mul u₂.cont_dxx)).mul δ₂.cont_val
    rw [iint_add_on hT.le hL.le c1 c2, mul_add]
    exact d1.add d2
  · have e1 : Stationary α (v ^ 2) T L u₁ := by
      intro φ ψ hφ hψ a b c d
      have h := (hstat φ ψ hφ hψ a b c d).1
      have hf : (fun ε => actQ α v T L (u₁.toRTrial.addSmul (prodR T L φ ψ (c1_of_smooth hφ)
          (c1_of_smooth hψ)) ε) u₂.toRTrial) = fun ε => act α (v ^ 2) T L (u₁.toRTrial.addSmul
          (prodR T L φ ψ (c1_of_smooth hφ) (c1_of_smooth hψ)) ε) + act α (v ^ 2) T L u₂.toRTrial :=
        funext fun ε => actQ_eq hT.le hL.le α v _ _
      rw [hf] at h
      simpa using h.add_const (-(act α (v ^ 2) T L u₂.toRTrial))
    have e2 : Stationary α (v ^ 2) T L u₂ := by
      intro φ ψ hφ hψ a b c d
      have h := (hstat φ ψ hφ hψ a b c d).2
      have hf : (fun ε => actQ α v T L u₁.toRTrial (u₂.toRTrial.addSmul (prodR T L φ ψ (c1_of_smooth hφ)
          (c1_of_smooth hψ)) ε)) = fun ε => act α (v ^ 2) T L u₁.toRTrial + act α (v ^ 2) T L
          (u₂.toRTrial.addSmul (prodR T L φ ψ (c1_of_smooth hφ) (c1_of_smooth hψ)) ε) :=
        funext fun ε => actQ_eq hT.le hL.le α v _ _
      rw [hf] at h
      simpa using h.const_add (-(act α (v ^ 2) T L u₁.toRTrial))
    intro τ hτ ξ hξ
    exact ⟨euler hT hL α (v ^ 2) hα u₁ e1 τ hτ ξ hξ, euler hT hL α (v ^ 2) hα u₂ e2 τ hτ ξ hξ⟩
  · have := (((hasDerivAt_id' a₁).pow 2).add_const (a₂ ^ 2)).sub_const (v ^ 2 * (b₁ ^ 2 + b₂ ^ 2))
      |>.const_mul (α / 2)
    convert this using 1; ring
  · have := (((hasDerivAt_id' a₂).pow 2).const_add (a₁ ^ 2)).sub_const (v ^ 2 * (b₁ ^ 2 + b₂ ^ 2))
      |>.const_mul (α / 2)
    convert this using 1; ring

/-- Stationarity of the flavour action along every smooth product variation. -/
def Pilot.R.Rect.StationaryF (I v T L : ℝ) (u : RField T L) : Prop :=
  ∀ (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ),
    φ 0 = 0 → φ T = 0 → ψ 0 = 0 → ψ L = 0 →
    HasDerivAt (fun ε => actF I v T L
      (u.toRTrial.addSmul (prodR T L φ ψ (c1_of_smooth hφ) (c1_of_smooth hψ)) ε)) 0 0

/-- **Faithful statement of `F.WAVE.var`** (F414-421, F877). Source, F418-421: "Integration by parts gives an
interior variation proportional to `−⟨u_ττ − v²u_ξξ, δu⟩`. The spatial term `−𝓘v²[u_ξδu]₀ᴸ/L` and the two
time-end variations vanish. Hence `u_ττ = v²u_ξξ`." The state is given on the closed rectangle only, the action is
the stated Form (F0 = I-fl P1-P3, **UNTRACED**). The first conjunct keeps the spatial boundary term for a
variation vanishing at the two time ends only; the second says it vanishes for fixed ends. Audit (LEAN-3, M):
"Fixed-end variation and Euler equation proved for C2 fields on all of R^2; source: smooth states on the closed
interval with fixed ends; no Targets goal records the extension past the ends (same difference as Q.VAR.euler).
Content of the claim unchanged." -/
def Pilot.Faithful.F_WAVE_var : Prop :=
  ∀ (I v T L : ℝ), 0 < T → 0 < L → ∀ u : RField T L,
    (∀ δ : RTrial T L, (∀ ξ ∈ Icc 0 L, δ.val 0 ξ = 0) → (∀ ξ ∈ Icc 0 L, δ.val T ξ = 0) →
      HasDerivAt (fun ε => actF I v T L (u.toRTrial.addSmul δ ε))
        (-I * (∫ τ in (0:ℝ)..T, 1 / L * ∫ ξ in (0:ℝ)..L, (u.dtt τ ξ - v ^ 2 * u.dxx τ ξ) * δ.val τ ξ) -
          I * v ^ 2 / L * ∫ τ in (0:ℝ)..T, (u.dx τ L * δ.val τ L - u.dx τ 0 * δ.val τ 0)) 0) ∧
    (∀ δ : RTrial T L, Vanishes δ →
      ∫ τ in (0:ℝ)..T, (u.dx τ L * δ.val τ L - u.dx τ 0 * δ.val τ 0) = 0) ∧
    (I ≠ 0 → StationaryF I v T L u →
      ∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, u.dtt τ ξ = v ^ 2 * u.dxx τ ξ)

theorem Pilot.Closed.F_WAVE_var : Pilot.Faithful.F_WAVE_var := by
  intro I v T L hT hL u
  refine ⟨fun δ h0 hTT => ?_, fun δ hδ => ?_, fun hI hstat => ?_⟩
  · have d := first_variation_bdry hT.le hL.le (I / L) (v ^ 2) u δ h0 hTT
    have hf : (fun ε => actF I v T L (u.toRTrial.addSmul δ ε)) =
        fun ε => act (I / L) (v ^ 2) T L (u.toRTrial.addSmul δ ε) := funext fun ε => actF_eq I v _
    rw [hf, intervalIntegral.integral_const_mul]
    convert d using 1
    ring
  · have e : ∀ τ ∈ uIcc 0 T, (u.dx τ L * δ.val τ L - u.dx τ 0 * δ.val τ 0) = 0 := by
      intro τ hτ
      rw [uIcc_of_le hT.le] at hτ
      rw [hδ.2.2.1 τ hτ, hδ.2.2.2 τ hτ]; ring
    rw [intervalIntegral.integral_congr e]; simp
  · have hst : Stationary (I / L) (v ^ 2) T L u := by
      intro φ ψ hφ hψ a b c d
      have h := hstat φ ψ hφ hψ a b c d
      rwa [show (fun ε => actF I v T L (u.toRTrial.addSmul (prodR T L φ ψ (c1_of_smooth hφ)
          (c1_of_smooth hψ)) ε)) = fun ε => act (I / L) (v ^ 2) T L (u.toRTrial.addSmul
          (prodR T L φ ψ (c1_of_smooth hφ) (c1_of_smooth hψ)) ε) from
        funext fun ε => actF_eq I v _] at h
    exact euler hT hL (I / L) (v ^ 2) (div_ne_zero hI hL.ne') u hst

/-- **Faithful statement of `Q.VAR.Jdot`** (Q248-252). Source: "`J_Q = α∫₀ᴸ ε(u, u̇)dξ`,
`J̇_Q = αv²∫₀ᴸ ε(u, u″)dξ = αv²[ε(u, u′)]₀ᴸ = 0`. The last equality uses the fixed ends for smooth states." The
state is a smooth solution given on the closed rectangle only, with fixed ends; `J̇_Q` is the derivative at every
interior clock reading, and `J_Q` is constant on the closed clock interval. Audit (LEAN-3, M): "J_Q' = 0 proved
for C2 functions on RxR with the wave equation imposed on all of RxR; source: smooth states on the interval with
fixed ends. No goal records the interval version." -/
def Pilot.Faithful.Q_VAR_Jdot : Prop :=
  ∀ (α v T L : ℝ), 0 < T → 0 < L → ∀ (u₁ u₂ : RField T L),
    (∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, u₁.dtt τ ξ = v ^ 2 * u₁.dxx τ ξ ∧ u₂.dtt τ ξ = v ^ 2 * u₂.dxx τ ξ) →
    (∀ τ ∈ Icc 0 T, u₁.val τ 0 = 0 ∧ u₁.val τ L = 0 ∧ u₂.val τ 0 = 0 ∧ u₂.val τ L = 0) →
    (∀ τ ∈ Ioo 0 T, HasDerivAt (Jq α L u₁.toRTrial u₂.toRTrial)
      (α * v ^ 2 * ∫ ξ in (0:ℝ)..L, (u₁.val τ ξ * u₂.dxx τ ξ - u₂.val τ ξ * u₁.dxx τ ξ)) τ) ∧
    (∀ τ ∈ Icc 0 T, α * v ^ 2 * ∫ ξ in (0:ℝ)..L, (u₁.val τ ξ * u₂.dxx τ ξ - u₂.val τ ξ * u₁.dxx τ ξ) =
      α * v ^ 2 * ((u₁.val τ L * u₂.dx τ L - u₂.val τ L * u₁.dx τ L) -
        (u₁.val τ 0 * u₂.dx τ 0 - u₂.val τ 0 * u₁.dx τ 0))) ∧
    (∀ τ ∈ Icc 0 T, α * v ^ 2 * ((u₁.val τ L * u₂.dx τ L - u₂.val τ L * u₁.dx τ L) -
        (u₁.val τ 0 * u₂.dx τ 0 - u₂.val τ 0 * u₁.dx τ 0)) = 0) ∧
    (∀ τ ∈ Ioo 0 T, HasDerivAt (Jq α L u₁.toRTrial u₂.toRTrial) 0 τ) ∧
    (∀ τ ∈ Icc 0 T, Jq α L u₁.toRTrial u₂.toRTrial τ = Jq α L u₁.toRTrial u₂.toRTrial 0)

theorem Pilot.Closed.Q_VAR_Jdot : Pilot.Faithful.Q_VAR_Jdot := by
  intro α v T L hT hL u₁ u₂ hw hends
  have hbr : ∀ τ ∈ Icc 0 T, α * v ^ 2 * ((u₁.val τ L * u₂.dx τ L - u₂.val τ L * u₁.dx τ L) -
      (u₁.val τ 0 * u₂.dx τ 0 - u₂.val τ 0 * u₁.dx τ 0)) = 0 := by
    intro τ hτ
    obtain ⟨a, b, c, d⟩ := hends τ hτ
    rw [a, b, c, d]; ring
  have hd : ∀ τ ∈ Ioo 0 T, HasDerivAt (Jq α L u₁.toRTrial u₂.toRTrial) 0 τ := by
    intro τ hτ
    have := Jq_hasDerivAt hT.le hL.le α v u₁ u₂ hw hτ
    rwa [int_eps_dxx hL.le u₁ u₂ (Ioo_subset_Icc_self hτ),
      hbr τ (Ioo_subset_Icc_self hτ)] at this
  refine ⟨fun τ hτ => Jq_hasDerivAt hT.le hL.le α v u₁ u₂ hw hτ,
    fun τ hτ => by rw [int_eps_dxx hL.le u₁ u₂ hτ], hbr, hd,
    const_of_deriv_zero (Jq_cont hT.le hL.le α _ _) hd⟩

/-- **Faithful statement of `F.WAVE.modalE`** (F13, F437, F444, F482, F879, F934). Source, F431-437: on the
energy domain "`q_n = ⟨u, φ_n⟩, r_n = ⟨u_τ, φ_n⟩, q̇_n = r_n, ṙ_n = −ω_n²q_n`", and
"`E_n = (𝓘/2)(r_n² + ω_n²q_n²)`, `Ė_n = 𝓘r_n(ṙ_n + ω_n²q_n) = 0`"; F444-446: "The ideal pure-sector reading is
`n` when `E_n > 0` and all other `E_j = 0` ... so the occupied index persists." Here the modal equations are
derived from the field equation of a smooth fixed-end solution given on the closed rectangle, for **each** mode,
and each modal energy is constant on the clock interval; a pure reading persists. Audit (LEAN-3, M): "F437 claims
dE_n/dtau = I r_n(r_n' + omega_n^2 q_n) = 0 for each mode; Lean proves only that the total energy of a smooth
fixed-end solution is constant." -/
def Pilot.Faithful.F_WAVE_modalE : Prop :=
  ∀ (I v T L : ℝ), 0 < T → 0 < L → ∀ u : RField T L,
    (∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, u.dtt τ ξ = v ^ 2 * u.dxx τ ξ) →
    (∀ τ ∈ Icc 0 T, u.val τ 0 = 0 ∧ u.val τ L = 0) →
    (∀ n : ℕ, 1 ≤ n →
      (∀ τ ∈ Ioo 0 T, HasDerivAt (qn L u.toRTrial n) (rn L u.toRTrial n τ) τ ∧
        HasDerivAt (rn L u.toRTrial n) (-(om v L n) ^ 2 * qn L u.toRTrial n τ) τ ∧
        HasDerivAt (En I v L u.toRTrial n)
          (I * rn L u.toRTrial n τ * (-(om v L n) ^ 2 * qn L u.toRTrial n τ +
            om v L n ^ 2 * qn L u.toRTrial n τ)) τ ∧
        I * rn L u.toRTrial n τ * (-(om v L n) ^ 2 * qn L u.toRTrial n τ +
            om v L n ^ 2 * qn L u.toRTrial n τ) = 0) ∧
      ∀ τ ∈ Icc 0 T, En I v L u.toRTrial n τ = En I v L u.toRTrial n 0) ∧
    (∀ n : ℕ, 1 ≤ n → 0 < En I v L u.toRTrial n 0 →
      (∀ j : ℕ, 1 ≤ j → j ≠ n → En I v L u.toRTrial j 0 = 0) →
      ∀ τ ∈ Icc 0 T, 0 < En I v L u.toRTrial n τ ∧
        ∀ j : ℕ, 1 ≤ j → j ≠ n → En I v L u.toRTrial j τ = 0)

theorem Pilot.Closed.F_WAVE_modalE : Pilot.Faithful.F_WAVE_modalE := by
  intro I v T L hT hL u hw hends
  refine ⟨fun n _ => ?_, fun n _ hpos hzero τ hτ => ?_⟩
  · obtain ⟨h1, h2⟩ := modal_laws hT hL I v u hw hends n
    exact ⟨fun τ hτ => ⟨(h1 τ hτ).1, (h1 τ hτ).2.1, (h1 τ hτ).2.2, by ring⟩, h2⟩
  · refine ⟨?_, fun j hj hjn => ?_⟩
    · rw [(modal_laws hT hL I v u hw hends n).2 τ hτ]; exact hpos
    · rw [(modal_laws hT hL I v u hw hends j).2 τ hτ]; exact hzero j hj hjn

/-- **Faithful statement of `F.PORT.reflect`** (F560). Source: "`C = Re(z₁²z̄₂)` is constant in free motion since
`2ω₁ = ω₂`. Reflection of the interval reverses `z₂`, preserves `z₁`, and hence reverses `C`." With
`z_n = √(𝓘/2)(ω_nq_n + ir_n)` (F466) built from the modal projections of the state: `C` is constant for every
smooth fixed-end solution on the closed rectangle; the reflected state `u(τ, L − ξ)` is again such a solution;
its projections are `(−1)^{n+1}` times those of `u` (the coefficient transport); hence `z₁` is kept, `z₂` and
`C` reversed, at every clock reading. Audit (LEAN-3, M): "Lean proves the profile sign (-1)^{n+1} and
Re(z1^2 conj(-z2)) = -C; that reflection keeps z1 and reverses z2 (the coefficient transport) is not proved." -/
def Pilot.Faithful.F_PORT_reflect : Prop :=
  ∀ (I v T L : ℝ), 0 < T → 0 < L → ∀ u : RField T L,
    (∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, u.dtt τ ξ = v ^ 2 * u.dxx τ ξ) →
    (∀ τ ∈ Icc 0 T, u.val τ 0 = 0 ∧ u.val τ L = 0) →
    (∀ τ ∈ Icc 0 T, Cw I v L u.toRTrial τ = Cw I v L u.toRTrial 0) ∧
    (∀ τ ξ, u.reflect.val τ ξ = u.val τ (L - ξ) ∧ u.reflect.dt τ ξ = u.dt τ (L - ξ)) ∧
    (∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, u.reflect.dtt τ ξ = v ^ 2 * u.reflect.dxx τ ξ) ∧
    (∀ τ ∈ Icc 0 T, u.reflect.val τ 0 = 0 ∧ u.reflect.val τ L = 0) ∧
    (∀ (n : ℕ) (τ : ℝ), qn L u.reflect.toRTrial n τ = (-1) ^ (n + 1) * qn L u.toRTrial n τ ∧
      rn L u.reflect.toRTrial n τ = (-1) ^ (n + 1) * rn L u.toRTrial n τ) ∧
    (∀ τ, zq I v L u.reflect.toRTrial 1 τ = zq I v L u.toRTrial 1 τ ∧
      zq I v L u.reflect.toRTrial 2 τ = -zq I v L u.toRTrial 2 τ ∧
      Cw I v L u.reflect.toRTrial τ = -Cw I v L u.toRTrial τ)

theorem Pilot.Closed.F_PORT_reflect : Pilot.Faithful.F_PORT_reflect := by
  intro I v T L hT hL u hw hends
  have hz1 : ∀ τ, zq I v L u.reflect.toRTrial 1 τ = zq I v L u.toRTrial 1 τ := by
    intro τ; unfold zq; rw [qn_reflect hL, rn_reflect hL]; norm_num
  have hz2 : ∀ τ, zq I v L u.reflect.toRTrial 2 τ = -zq I v L u.toRTrial 2 τ := by
    intro τ; unfold zq; rw [qn_reflect hL, rn_reflect hL]; push_cast; ring
  refine ⟨Cw_const hT hL I v u hw hends, fun τ ξ => ⟨rfl, rfl⟩, fun τ hτ ξ hξ => ?_,
    fun τ hτ => ⟨?_, ?_⟩, fun n τ => ⟨qn_reflect hL u n τ, rn_reflect hL u n τ⟩,
    fun τ => ⟨hz1 τ, hz2 τ, ?_⟩⟩
  · show u.dtt τ (L - ξ) = v ^ 2 * u.dxx τ (L - ξ)
    exact hw τ hτ (L - ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  · show u.val τ (L - 0) = 0; rw [sub_zero]; exact (hends τ hτ).2
  · show u.val τ (L - L) = 0; rw [sub_self]; exact (hends τ hτ).1
  · unfold Cw
    rw [hz1, hz2]
    exact Patterns.Analysis.Flavour.reflection_reverses_witness _ _

/-- **Faithful statement of `F.PORT.copy`** (F552-558). Source: "Register the electric and flavour clocks, choose
`v_Q/L_Q = v/L`, and take the electric wave `u_Q(ξ_Q,τ) = √(𝓘/(α_QL_Q)) u(Lξ_Q/L_Q, τ) e` for a fixed unit
vector `e` in its value plane. Differentiating twice in `ξ_Q` gives the required wave equation. Changing variable
to `ξ_Q/L_Q` gives the same energy. Value and velocity are collinear, so the electric circulation vanishes
pointwise. The same scalar history, including its nodes, can therefore occur on a neutral electric preparation."
For every smooth fixed-end flavour solution on `[0, T] × [0, L]`, the copy is a smooth fixed-end solution of the
electric wave equation on `[0, T] × [0, L_Q]` (the whole history), with the same energy and zero circulation at
every clock reading. Audit (LEAN-3, M): "Lean gives ends, scaled gradient, equal energy and zero circulation at
one clock reading; F557 also claims the copy solves the electric wave equation, so the whole history occurs." -/
def Pilot.Faithful.F_PORT_copy : Prop :=
  ∀ (I αQ LQ L v vQ T : ℝ), 0 < I → 0 < αQ → 0 < LQ → 0 < L → 0 < T → vQ / LQ = v / L →
  ∀ e₁ e₂ : ℝ, e₁ ^ 2 + e₂ ^ 2 = 1 → ∀ u : RField T L,
    (∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 L, u.dtt τ ξ = v ^ 2 * u.dxx τ ξ) →
    (∀ τ ∈ Icc 0 T, u.val τ 0 = 0 ∧ u.val τ L = 0) →
    ∃ w₁ w₂ : RField T LQ,
      (∀ τ ξ, w₁.val τ ξ = Real.sqrt (I / (αQ * LQ)) * e₁ * u.val τ (L / LQ * ξ) ∧
        w₂.val τ ξ = Real.sqrt (I / (αQ * LQ)) * e₂ * u.val τ (L / LQ * ξ) ∧
        w₁.dt τ ξ = Real.sqrt (I / (αQ * LQ)) * e₁ * u.dt τ (L / LQ * ξ) ∧
        w₂.dt τ ξ = Real.sqrt (I / (αQ * LQ)) * e₂ * u.dt τ (L / LQ * ξ) ∧
        w₁.dx τ ξ = Real.sqrt (I / (αQ * LQ)) * e₁ * (u.dx τ (L / LQ * ξ) * (L / LQ)) ∧
        w₂.dx τ ξ = Real.sqrt (I / (αQ * LQ)) * e₂ * (u.dx τ (L / LQ * ξ) * (L / LQ)) ∧
        w₁.dtt τ ξ = Real.sqrt (I / (αQ * LQ)) * e₁ * u.dtt τ (L / LQ * ξ) ∧
        w₂.dtt τ ξ = Real.sqrt (I / (αQ * LQ)) * e₂ * u.dtt τ (L / LQ * ξ) ∧
        w₁.dxx τ ξ = Real.sqrt (I / (αQ * LQ)) * e₁ * (u.dxx τ (L / LQ * ξ) * (L / LQ) * (L / LQ)) ∧
        w₂.dxx τ ξ = Real.sqrt (I / (αQ * LQ)) * e₂ * (u.dxx τ (L / LQ * ξ) * (L / LQ) * (L / LQ))) ∧
      (∀ τ ∈ Icc 0 T, ∀ ξ ∈ Icc 0 LQ,
        w₁.dtt τ ξ = vQ ^ 2 * w₁.dxx τ ξ ∧ w₂.dtt τ ξ = vQ ^ 2 * w₂.dxx τ ξ) ∧
      (∀ τ ∈ Icc 0 T, w₁.val τ 0 = 0 ∧ w₁.val τ LQ = 0 ∧ w₂.val τ 0 = 0 ∧ w₂.val τ LQ = 0) ∧
      (∀ τ, αQ / 2 * ∫ ξ in (0:ℝ)..LQ, ((w₁.dt τ ξ ^ 2 + w₂.dt τ ξ ^ 2) +
          vQ ^ 2 * (w₁.dx τ ξ ^ 2 + w₂.dx τ ξ ^ 2)) =
        I / 2 * (1 / L * ∫ ξ in (0:ℝ)..L, (u.dt τ ξ ^ 2 + v ^ 2 * u.dx τ ξ ^ 2))) ∧
      (∀ τ ξ, w₁.val τ ξ * w₂.dt τ ξ - w₂.val τ ξ * w₁.dt τ ξ = 0) ∧
      (∀ τ, Jq αQ LQ w₁.toRTrial w₂.toRTrial τ = 0)

theorem Pilot.Closed.F_PORT_copy : Pilot.Faithful.F_PORT_copy := by
  intro I αQ LQ L v vQ T hI hα hLQ hL hT hv e₁ e₂ he u hw hends
  have hk : MapsTo (fun ξ => L / LQ * ξ) (Icc 0 LQ) (Icc 0 L) := by
    intro ξ hξ
    refine ⟨by have := hξ.1; positivity, ?_⟩
    have : L / LQ * ξ ≤ L / LQ * LQ := mul_le_mul_of_nonneg_left hξ.2 (by positivity)
    rwa [div_mul_cancel₀ L hLQ.ne'] at this
  set c := Real.sqrt (I / (αQ * LQ)) with hc
  have hc2 : c ^ 2 = I / (αQ * LQ) := Real.sq_sqrt (by positivity)
  have hvv : vQ ^ 2 * (L / LQ) ^ 2 = v ^ 2 := by
    have : vQ * (L / LQ) = v := by field_simp at hv ⊢; linarith
    rw [← this]; ring
  refine ⟨u.copy LQ (L / LQ) (c * e₁) hk, u.copy LQ (L / LQ) (c * e₂) hk,
    fun τ ξ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun τ hτ ξ hξ => ⟨?_, ?_⟩,
    fun τ hτ => ⟨?_, ?_, ?_, ?_⟩, fun τ => ?_, fun τ ξ => ?_, fun τ => ?_⟩
  · show c * e₁ * u.dtt τ (L / LQ * ξ) = vQ ^ 2 * (c * e₁ * (u.dxx τ (L / LQ * ξ) * (L / LQ) * (L / LQ)))
    rw [hw τ hτ _ (hk hξ), ← hvv]; ring
  · show c * e₂ * u.dtt τ (L / LQ * ξ) = vQ ^ 2 * (c * e₂ * (u.dxx τ (L / LQ * ξ) * (L / LQ) * (L / LQ)))
    rw [hw τ hτ _ (hk hξ), ← hvv]; ring
  · show c * e₁ * u.val τ (L / LQ * 0) = 0; rw [mul_zero, (hends τ hτ).1, mul_zero]
  · show c * e₁ * u.val τ (L / LQ * LQ) = 0
    rw [div_mul_cancel₀ L hLQ.ne', (hends τ hτ).2, mul_zero]
  · show c * e₂ * u.val τ (L / LQ * 0) = 0; rw [mul_zero, (hends τ hτ).1, mul_zero]
  · show c * e₂ * u.val τ (L / LQ * LQ) = 0
    rw [div_mul_cancel₀ L hLQ.ne', (hends τ hτ).2, mul_zero]
  · show αQ / 2 * ∫ ξ in (0:ℝ)..LQ, (((c * e₁ * u.dt τ (L / LQ * ξ)) ^ 2 + (c * e₂ * u.dt τ (L / LQ * ξ)) ^ 2) +
        vQ ^ 2 * ((c * e₁ * (u.dx τ (L / LQ * ξ) * (L / LQ))) ^ 2 +
          (c * e₂ * (u.dx τ (L / LQ * ξ) * (L / LQ))) ^ 2)) =
      I / 2 * (1 / L * ∫ ξ in (0:ℝ)..L, (u.dt τ ξ ^ 2 + v ^ 2 * u.dx τ ξ ^ 2))
    have e : ∀ ξ, ((c * e₁ * u.dt τ (L / LQ * ξ)) ^ 2 + (c * e₂ * u.dt τ (L / LQ * ξ)) ^ 2) +
        vQ ^ 2 * ((c * e₁ * (u.dx τ (L / LQ * ξ) * (L / LQ))) ^ 2 +
          (c * e₂ * (u.dx τ (L / LQ * ξ) * (L / LQ))) ^ 2) =
        c ^ 2 * (fun y => u.dt τ y ^ 2 + v ^ 2 * u.dx τ y ^ 2) (L / LQ * ξ) := by
      intro ξ
      simp only
      rw [← hvv]
      linear_combination (c ^ 2 * (u.dt τ (L / LQ * ξ) ^ 2 + vQ ^ 2 * (L / LQ) ^ 2 *
        u.dx τ (L / LQ * ξ) ^ 2)) * he
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun y => u.dt τ y ^ 2 + v ^ 2 * u.dx τ y ^ 2)
        (div_ne_zero hL.ne' hLQ.ne'), smul_eq_mul, mul_zero, div_mul_cancel₀ L hLQ.ne', hc2]
    field_simp
  · show c * e₁ * u.val τ (L / LQ * ξ) * (c * e₂ * u.dt τ (L / LQ * ξ)) -
      c * e₂ * u.val τ (L / LQ * ξ) * (c * e₁ * u.dt τ (L / LQ * ξ)) = 0
    ring
  · unfold Jq
    have : ∀ ξ, (u.copy LQ (L / LQ) (c * e₁) hk).val τ ξ * (u.copy LQ (L / LQ) (c * e₂) hk).dt τ ξ -
        (u.copy LQ (L / LQ) (c * e₂) hk).val τ ξ * (u.copy LQ (L / LQ) (c * e₁) hk).dt τ ξ = 0 := by
      intro ξ
      show c * e₁ * u.val τ (L / LQ * ξ) * (c * e₂ * u.dt τ (L / LQ * ξ)) -
        c * e₂ * u.val τ (L / LQ * ξ) * (c * e₁ * u.dt τ (L / LQ * ξ)) = 0
      ring
    simp only [this, intervalIntegral.integral_zero, mul_zero]
