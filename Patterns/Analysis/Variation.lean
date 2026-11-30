import Mathlib

/-!
# Patterns.Analysis.Variation (agent B, LEAN-2B)

First variations of the quadratic wave actions of the electric (Q), colour (C), flavour (F),
inertia (I), gravitational-coupling receiver (G) and charge-coupling receiver (E) spaces, the
Euler equations that follow from stationarity, and the conservation and power laws of smooth
solutions.

Contract claims (LEAN-1, B5): `Q.VAR` (Q245-252), `C.VAR` (C325-351), `F.WAVE` variation
(F414-421), `I.WAVE` variation and energy (I294-309), `G.WORK` variation and power (G351-367),
`E.VAR` free-receiver variation (E274-280).

Physical premises.  The action of each space is the stated Form: `Q0` (Q235-252), `C0`
(CC-P01/P02, C319-329), `F0` (I-fl P1-P3, F414-421), `I0` (IP1, IP2, IP4, I290-309),
`G0` (GP2, GP3, G347-367), `E0` (EQP1, E274-280).  All are L2 UNTRACED physical selections in the
contract's register B2.  They enter here only as the explicit constants `c₁`, `c₂` and the
integrand of `action`; the boundary behaviour (fixed ends, periodic, twisted) enters as an explicit
hypothesis on the variation.  No other physical input enters this module.

Trial class.  A `Trial` has continuous first partial derivatives on `ℝ × ℝ`; a `Field` has
continuous second partial derivatives, with one mixed derivative valid in both orders.  The
source's smooth states on the closed interval are taken as fields defined on all of `ℝ × ℝ`
(recorded as a difference from the source wording in the report).  A trial never contains the
Euler equation; the Euler equation is a conclusion here.
-/

namespace Patterns.Analysis.Variation

open MeasureTheory intervalIntegral Set Filter Topology

/-! ## Trial fields -/

/-- A trial field with continuous first partial derivatives on `ℝ × ℝ`.
The first argument is the internal-clock reading, the second the internal coordinate. -/
structure Trial where
  val : ℝ → ℝ → ℝ
  dt : ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ
  has_dt : ∀ τ ξ, HasDerivAt (fun t => val t ξ) (dt τ ξ) τ
  has_dx : ∀ τ ξ, HasDerivAt (fun x => val τ x) (dx τ ξ) ξ
  cont_val : Continuous (Function.uncurry val)
  cont_dt : Continuous (Function.uncurry dt)
  cont_dx : Continuous (Function.uncurry dx)

/-- A field with continuous second partial derivatives.  `dtx` is the mixed derivative, the
derivative of `dx` in time and of `dt` in space. -/
structure Field extends Trial where
  dtt : ℝ → ℝ → ℝ
  dxx : ℝ → ℝ → ℝ
  dtx : ℝ → ℝ → ℝ
  has_dtt : ∀ τ ξ, HasDerivAt (fun t => dt t ξ) (dtt τ ξ) τ
  has_dxx : ∀ τ ξ, HasDerivAt (fun x => dx τ x) (dxx τ ξ) ξ
  has_dxt : ∀ τ ξ, HasDerivAt (fun t => dx t ξ) (dtx τ ξ) τ
  has_dtx : ∀ τ ξ, HasDerivAt (fun x => dt τ x) (dtx τ ξ) ξ
  cont_dtt : Continuous (Function.uncurry dtt)
  cont_dxx : Continuous (Function.uncurry dxx)
  cont_dtx : Continuous (Function.uncurry dtx)

/-- The trial `u + ε δ`. -/
def Trial.addSmul (u δ : Trial) (ε : ℝ) : Trial where
  val τ ξ := u.val τ ξ + ε * δ.val τ ξ
  dt τ ξ := u.dt τ ξ + ε * δ.dt τ ξ
  dx τ ξ := u.dx τ ξ + ε * δ.dx τ ξ
  has_dt τ ξ := (u.has_dt τ ξ).add ((δ.has_dt τ ξ).const_mul ε)
  has_dx τ ξ := (u.has_dx τ ξ).add ((δ.has_dx τ ξ).const_mul ε)
  cont_val := by
    show Continuous (fun p : ℝ × ℝ => u.val p.1 p.2 + ε * δ.val p.1 p.2)
    exact u.cont_val.add (continuous_const.mul δ.cont_val)
  cont_dt := by
    show Continuous (fun p : ℝ × ℝ => u.dt p.1 p.2 + ε * δ.dt p.1 p.2)
    exact u.cont_dt.add (continuous_const.mul δ.cont_dt)
  cont_dx := by
    show Continuous (fun p : ℝ × ℝ => u.dx p.1 p.2 + ε * δ.dx p.1 p.2)
    exact u.cont_dx.add (continuous_const.mul δ.cont_dx)

/-! ## Integration helpers for continuous integrands on rectangles -/

section Helpers

variable {f g : ℝ → ℝ → ℝ}

lemma cont_slice_right (hf : Continuous (Function.uncurry f)) (τ : ℝ) :
    Continuous (fun ξ => f τ ξ) :=
  hf.comp (continuous_const.prodMk continuous_id)

lemma cont_slice_left (hf : Continuous (Function.uncurry f)) (ξ : ℝ) :
    Continuous (fun τ => f τ ξ) :=
  hf.comp (continuous_id.prodMk continuous_const)

lemma cont_mul2 (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry fun τ ξ => f τ ξ * g τ ξ) := by
  show Continuous (fun z : ℝ × ℝ => f z.1 z.2 * g z.1 z.2)
  exact hf.mul hg

lemma cont_inner (hf : Continuous (Function.uncurry f)) (a b : ℝ) :
    Continuous (fun τ => ∫ ξ in a..b, f τ ξ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b

lemma iint_add (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (T a b : ℝ) :
    ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, (f τ ξ + g τ ξ) =
      (∫ τ in (0:ℝ)..T, ∫ ξ in a..b, f τ ξ) + ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, g τ ξ := by
  have hin : ∀ τ, ∫ ξ in a..b, (f τ ξ + g τ ξ) = (∫ ξ in a..b, f τ ξ) + ∫ ξ in a..b, g τ ξ :=
    fun τ => intervalIntegral.integral_add ((cont_slice_right hf τ).intervalIntegrable _ _)
      ((cont_slice_right hg τ).intervalIntegrable _ _)
  simp_rw [hin]
  exact intervalIntegral.integral_add ((cont_inner hf a b).intervalIntegrable _ _)
    ((cont_inner hg a b).intervalIntegrable _ _)

lemma iint_sub (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (T a b : ℝ) :
    ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, (f τ ξ - g τ ξ) =
      (∫ τ in (0:ℝ)..T, ∫ ξ in a..b, f τ ξ) - ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, g τ ξ := by
  have hin : ∀ τ, ∫ ξ in a..b, (f τ ξ - g τ ξ) = (∫ ξ in a..b, f τ ξ) - ∫ ξ in a..b, g τ ξ :=
    fun τ => intervalIntegral.integral_sub ((cont_slice_right hf τ).intervalIntegrable _ _)
      ((cont_slice_right hg τ).intervalIntegrable _ _)
  simp_rw [hin]
  exact intervalIntegral.integral_sub ((cont_inner hf a b).intervalIntegrable _ _)
    ((cont_inner hg a b).intervalIntegrable _ _)

lemma iint_const_mul (c : ℝ) (T a b : ℝ) :
    ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, c * f τ ξ = c * ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, f τ ξ := by
  simp_rw [intervalIntegral.integral_const_mul]

lemma integrableOn_rect (hf : Continuous (Function.uncurry f)) (T a b : ℝ) :
    IntegrableOn (Function.uncurry f) (uIoc 0 T ×ˢ uIoc a b) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

lemma iint_swap (hf : Continuous (Function.uncurry f)) (T a b : ℝ) :
    ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, f τ ξ = ∫ ξ in a..b, ∫ τ in (0:ℝ)..T, f τ ξ :=
  intervalIntegral_intervalIntegral_swap (integrableOn_rect hf T a b)

/-- Differentiation under the interval integral for a jointly continuous integrand with a
jointly continuous time derivative. -/
theorem hasDerivAt_integral_of_continuous {F F' : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ τ ξ, HasDerivAt (fun t => F t ξ) (F' τ ξ) τ) (τ₀ : ℝ) :
    HasDerivAt (fun τ => ∫ ξ in a..b, F τ ξ) (∫ ξ in a..b, F' τ₀ ξ) τ₀ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall τ₀ 1 |>.prod (isCompact_uIcc (a := a) (b := b))
    ).exists_bound_of_continuousOn hF'.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (F := F) (F' := F') (x₀ := τ₀) (bound := fun _ => C)
    (s := Metric.ball τ₀ 1) (Metric.ball_mem_nhds τ₀ one_pos)
    (Eventually.of_forall fun τ => (cont_slice_right hF τ).aestronglyMeasurable)
    ((cont_slice_right hF τ₀).intervalIntegrable _ _)
    ((cont_slice_right hF' τ₀).aestronglyMeasurable)
    (Eventually.of_forall fun ξ hξ τ hτ => by
      have := hC (τ, ξ) ⟨Metric.ball_subset_closedBall hτ, uIoc_subset_uIcc hξ⟩
      simpa using this)
    intervalIntegrable_const
    (Eventually.of_forall fun ξ _ τ _ => hd τ ξ)
  exact key.2

end Helpers

/-! ## The quadratic wave action and its first variation -/

/-- The quadratic action `(c₁/2) ∫₀ᵀ ∫ₐᵇ (w_τ² - c₂(τ) w_ξ²) dξ dτ`.  The constant `c₁` collects
the storage coefficient and the normalisation of the measure; `c₂ τ` is the squared internal
speed, allowed to depend on the clock reading (the receiver of G has `c₂ = ν² F(s)`). -/
noncomputable def action (c₁ : ℝ) (c₂ : ℝ → ℝ) (T a b : ℝ) (w : Trial) : ℝ :=
  c₁ / 2 * ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, (w.dt τ ξ ^ 2 - c₂ τ * w.dx τ ξ ^ 2)

/-- The bilinear term of the action. -/
noncomputable def actionPair (c₂ : ℝ → ℝ) (T a b : ℝ) (u δ : Trial) : ℝ :=
  ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, (u.dt τ ξ * δ.dt τ ξ - c₂ τ * (u.dx τ ξ * δ.dx τ ξ))

/-- The expansion of the action along `u + ε δ` is an exact quadratic in `ε`. -/
theorem action_addSmul (c₁ : ℝ) {c₂ : ℝ → ℝ} (hc₂ : Continuous c₂) (T a b : ℝ) (u δ : Trial)
    (ε : ℝ) :
    action c₁ c₂ T a b (u.addSmul δ ε) =
      action c₁ c₂ T a b u + ε * (c₁ * actionPair c₂ T a b u δ) +
        ε ^ 2 * action c₁ c₂ T a b δ := by
  have hu1 : Continuous (Function.uncurry fun τ ξ => u.dt τ ξ ^ 2 - c₂ τ * u.dx τ ξ ^ 2) := by
    show Continuous (fun p : ℝ × ℝ => u.dt p.1 p.2 ^ 2 - c₂ p.1 * u.dx p.1 p.2 ^ 2)
    exact (u.cont_dt.pow 2).sub ((hc₂.comp continuous_fst).mul (u.cont_dx.pow 2))
  have hd1 : Continuous (Function.uncurry fun τ ξ => δ.dt τ ξ ^ 2 - c₂ τ * δ.dx τ ξ ^ 2) := by
    show Continuous (fun p : ℝ × ℝ => δ.dt p.1 p.2 ^ 2 - c₂ p.1 * δ.dx p.1 p.2 ^ 2)
    exact (δ.cont_dt.pow 2).sub ((hc₂.comp continuous_fst).mul (δ.cont_dx.pow 2))
  have hp1 : Continuous (Function.uncurry fun τ ξ =>
      u.dt τ ξ * δ.dt τ ξ - c₂ τ * (u.dx τ ξ * δ.dx τ ξ)) := by
    show Continuous (fun p : ℝ × ℝ =>
      u.dt p.1 p.2 * δ.dt p.1 p.2 - c₂ p.1 * (u.dx p.1 p.2 * δ.dx p.1 p.2))
    exact (u.cont_dt.mul δ.cont_dt).sub ((hc₂.comp continuous_fst).mul (u.cont_dx.mul δ.cont_dx))
  have hpt : ∀ τ ξ, ((u.addSmul δ ε).dt τ ξ ^ 2 - c₂ τ * (u.addSmul δ ε).dx τ ξ ^ 2) =
      ((u.dt τ ξ ^ 2 - c₂ τ * u.dx τ ξ ^ 2) +
        (2 * ε) * (u.dt τ ξ * δ.dt τ ξ - c₂ τ * (u.dx τ ξ * δ.dx τ ξ))) +
        ε ^ 2 * (δ.dt τ ξ ^ 2 - c₂ τ * δ.dx τ ξ ^ 2) := by
    intro τ ξ
    simp only [Trial.addSmul]
    ring
  unfold action actionPair
  simp_rw [hpt]
  have hA : Continuous (Function.uncurry fun τ ξ =>
      (2 * ε) * (u.dt τ ξ * δ.dt τ ξ - c₂ τ * (u.dx τ ξ * δ.dx τ ξ))) := by
    show Continuous (fun p : ℝ × ℝ =>
      (2 * ε) * (u.dt p.1 p.2 * δ.dt p.1 p.2 - c₂ p.1 * (u.dx p.1 p.2 * δ.dx p.1 p.2)))
    exact continuous_const.mul hp1
  have hB : Continuous (Function.uncurry fun τ ξ =>
      ε ^ 2 * (δ.dt τ ξ ^ 2 - c₂ τ * δ.dx τ ξ ^ 2)) := by
    show Continuous (fun p : ℝ × ℝ => ε ^ 2 * (δ.dt p.1 p.2 ^ 2 - c₂ p.1 * δ.dx p.1 p.2 ^ 2))
    exact continuous_const.mul hd1
  have hS : Continuous (Function.uncurry fun τ ξ =>
      (u.dt τ ξ ^ 2 - c₂ τ * u.dx τ ξ ^ 2) +
        (2 * ε) * (u.dt τ ξ * δ.dt τ ξ - c₂ τ * (u.dx τ ξ * δ.dx τ ξ))) := by
    show Continuous (fun p : ℝ × ℝ => (u.dt p.1 p.2 ^ 2 - c₂ p.1 * u.dx p.1 p.2 ^ 2) +
        (2 * ε) * (u.dt p.1 p.2 * δ.dt p.1 p.2 - c₂ p.1 * (u.dx p.1 p.2 * δ.dx p.1 p.2)))
    exact hu1.add hA
  rw [iint_add hS hB, iint_add hu1 hA, iint_const_mul, iint_const_mul]
  ring

/-- The derivative of `ε ↦ S[u + ε δ]` at `ε = 0` is `c₁` times the bilinear term. -/
theorem hasDerivAt_action_addSmul (c₁ : ℝ) {c₂ : ℝ → ℝ} (hc₂ : Continuous c₂) (T a b : ℝ)
    (u δ : Trial) :
    HasDerivAt (fun ε => action c₁ c₂ T a b (u.addSmul δ ε))
      (c₁ * actionPair c₂ T a b u δ) 0 := by
  simp_rw [action_addSmul c₁ hc₂ T a b u δ]
  have h1 : HasDerivAt (fun ε : ℝ => ε * (c₁ * actionPair c₂ T a b u δ))
      (c₁ * actionPair c₂ T a b u δ) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (c₁ * actionPair c₂ T a b u δ)
  have h2 : HasDerivAt (fun ε : ℝ => ε ^ 2 * action c₁ c₂ T a b δ) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0:ℝ)).mul_const (action c₁ c₂ T a b δ))
  have h3 := ((hasDerivAt_const (0:ℝ) (action c₁ c₂ T a b u)).add h1).add h2
  convert h3 using 1
  ring

/-- Integration by parts turns the bilinear term into the interior pairing with the wave
operator, when the variation vanishes at both clock endpoints and the spatial boundary product
`u_ξ δ` takes equal values at the two ends.  This single hypothesis covers fixed ends
(`δ = 0` at both ends), periodic and twisted (sign-reversing) fields. -/
theorem actionPair_eq_interior {c₂ : ℝ → ℝ} (hc₂ : Continuous c₂) (T a b : ℝ) (u : Field)
    (δ : Trial) (hT0 : ∀ ξ, δ.val 0 ξ = 0) (hTT : ∀ ξ, δ.val T ξ = 0)
    (hbd : ∀ τ, u.dx τ b * δ.val τ b = u.dx τ a * δ.val τ a) :
    actionPair c₂ T a b u.toTrial δ =
      -∫ τ in (0:ℝ)..T, ∫ ξ in a..b, (u.dtt τ ξ - c₂ τ * u.dxx τ ξ) * δ.val τ ξ := by
  -- continuity facts
  have c_tt : Continuous (Function.uncurry fun τ ξ => u.dt τ ξ * δ.dt τ ξ) := by
    show Continuous (fun p : ℝ × ℝ => u.dt p.1 p.2 * δ.dt p.1 p.2)
    exact u.cont_dt.mul δ.cont_dt
  have c_xx : Continuous (Function.uncurry fun τ ξ => c₂ τ * (u.dx τ ξ * δ.dx τ ξ)) := by
    show Continuous (fun p : ℝ × ℝ => c₂ p.1 * (u.dx p.1 p.2 * δ.dx p.1 p.2))
    exact (hc₂.comp continuous_fst).mul (u.cont_dx.mul δ.cont_dx)
  have c_a : Continuous (Function.uncurry fun τ ξ => u.dtt τ ξ * δ.val τ ξ) := by
    show Continuous (fun p : ℝ × ℝ => u.dtt p.1 p.2 * δ.val p.1 p.2)
    exact u.cont_dtt.mul δ.cont_val
  have c_b : Continuous (Function.uncurry fun τ ξ => c₂ τ * (u.dxx τ ξ * δ.val τ ξ)) := by
    show Continuous (fun p : ℝ × ℝ => c₂ p.1 * (u.dxx p.1 p.2 * δ.val p.1 p.2))
    exact (hc₂.comp continuous_fst).mul (u.cont_dxx.mul δ.cont_val)
  -- time integration by parts, for each spatial point
  have ibp_t : ∀ ξ, ∫ τ in (0:ℝ)..T, u.dt τ ξ * δ.dt τ ξ =
      -∫ τ in (0:ℝ)..T, u.dtt τ ξ * δ.val τ ξ := by
    intro ξ
    have := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => u.dt t ξ) (v := fun t => δ.val t ξ) (u' := fun t => u.dtt t ξ)
      (v' := fun t => δ.dt t ξ) (a := 0) (b := T)
      (fun t _ => u.has_dtt t ξ) (fun t _ => δ.has_dt t ξ)
      ((cont_slice_left u.cont_dtt ξ).intervalIntegrable _ _)
      ((cont_slice_left δ.cont_dt ξ).intervalIntegrable _ _)
    rw [this, hT0, hTT]
    ring
  -- space integration by parts, for each clock reading
  have ibp_x : ∀ τ, ∫ ξ in a..b, u.dx τ ξ * δ.dx τ ξ = -∫ ξ in a..b, u.dxx τ ξ * δ.val τ ξ := by
    intro τ
    have := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => u.dx τ x) (v := fun x => δ.val τ x) (u' := fun x => u.dxx τ x)
      (v' := fun x => δ.dx τ x) (a := a) (b := b)
      (fun x _ => u.has_dxx τ x) (fun x _ => δ.has_dx τ x)
      ((cont_slice_right u.cont_dxx τ).intervalIntegrable _ _)
      ((cont_slice_right δ.cont_dx τ).intervalIntegrable _ _)
    rw [this, hbd τ]
    ring
  unfold actionPair
  rw [iint_sub c_tt c_xx]
  have e1 : ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, u.dt τ ξ * δ.dt τ ξ =
      -∫ τ in (0:ℝ)..T, ∫ ξ in a..b, u.dtt τ ξ * δ.val τ ξ := by
    rw [iint_swap c_tt, iint_swap c_a]
    simp_rw [ibp_t]
    rw [intervalIntegral.integral_neg]
  have e2 : ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, c₂ τ * (u.dx τ ξ * δ.dx τ ξ) =
      -∫ τ in (0:ℝ)..T, ∫ ξ in a..b, c₂ τ * (u.dxx τ ξ * δ.val τ ξ) := by
    simp_rw [intervalIntegral.integral_const_mul, ibp_x]
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext τ
    ring
  rw [e1, e2]
  have hsplit : ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, (u.dtt τ ξ - c₂ τ * u.dxx τ ξ) * δ.val τ ξ =
      (∫ τ in (0:ℝ)..T, ∫ ξ in a..b, u.dtt τ ξ * δ.val τ ξ) -
        ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, c₂ τ * (u.dxx τ ξ * δ.val τ ξ) := by
    rw [← iint_sub c_a c_b]
    congr 1
    funext τ
    congr 1
    funext ξ
    ring
  rw [hsplit]
  ring

/-- **General first variation.**  `d/dε S[u + ε δ] |₀ = -c₁ ∫∫ (u_ττ - c₂ u_ξξ) δ`. -/
theorem firstVariation (c₁ : ℝ) {c₂ : ℝ → ℝ} (hc₂ : Continuous c₂) (T a b : ℝ) (u : Field)
    (δ : Trial) (hT0 : ∀ ξ, δ.val 0 ξ = 0) (hTT : ∀ ξ, δ.val T ξ = 0)
    (hbd : ∀ τ, u.dx τ b * δ.val τ b = u.dx τ a * δ.val τ a) :
    HasDerivAt (fun ε => action c₁ c₂ T a b (u.toTrial.addSmul δ ε))
      (-c₁ * ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, (u.dtt τ ξ - c₂ τ * u.dxx τ ξ) * δ.val τ ξ) 0 := by
  have h := hasDerivAt_action_addSmul c₁ hc₂ T a b u.toTrial δ
  rw [actionPair_eq_interior hc₂ T a b u δ hT0 hTT hbd] at h
  simpa [neg_mul, mul_neg] using h

/-! ## From stationarity to the Euler equation -/

/-- A `C^∞` bump on `ℝ`, positive exactly on `(p, q)`. -/
noncomputable def bump (p q : ℝ) (t : ℝ) : ℝ := expNegInvGlue ((t - p) * (q - t))

lemma bump_contDiff (p q : ℝ) : ContDiff ℝ 1 (bump p q) := by
  unfold bump
  have h : ContDiff ℝ 1 (fun t : ℝ => (t - p) * (q - t)) := by fun_prop
  exact (expNegInvGlue.contDiff (n := 1)).comp h

lemma bump_nonneg (p q t : ℝ) : 0 ≤ bump p q t := expNegInvGlue.nonneg _

lemma bump_pos {p q t : ℝ} (h : t ∈ Ioo p q) : 0 < bump p q t :=
  expNegInvGlue.pos_of_pos (mul_pos (sub_pos.2 h.1) (sub_pos.2 h.2))

lemma bump_eq_zero {p q t : ℝ} (hpq : p ≤ q) (h : t ∉ Ioo p q) : bump p q t = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- The product trial `(τ, ξ) ↦ φ τ * ψ ξ` of two `C¹` functions. -/
noncomputable def prodTrial (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) : Trial where
  val τ ξ := φ τ * ψ ξ
  dt τ ξ := deriv φ τ * ψ ξ
  dx τ ξ := φ τ * deriv ψ ξ
  has_dt τ ξ := ((hφ.differentiable one_ne_zero τ).hasDerivAt).mul_const (ψ ξ)
  has_dx τ ξ := ((hψ.differentiable one_ne_zero ξ).hasDerivAt).const_mul (φ τ)
  cont_val := by
    show Continuous (fun p : ℝ × ℝ => φ p.1 * ψ p.2)
    exact (hφ.continuous.comp continuous_fst).mul (hψ.continuous.comp continuous_snd)
  cont_dt := by
    show Continuous (fun p : ℝ × ℝ => deriv φ p.1 * ψ p.2)
    exact ((hφ.continuous_deriv le_rfl).comp continuous_fst).mul (hψ.continuous.comp continuous_snd)
  cont_dx := by
    show Continuous (fun p : ℝ × ℝ => φ p.1 * deriv ψ p.2)
    exact (hφ.continuous.comp continuous_fst).mul ((hψ.continuous_deriv le_rfl).comp continuous_snd)

lemma integral_pos_of_nonneg_of_pos_on {F : ℝ → ℝ} (hF : Continuous F) {a b p q : ℝ}
    (hap : a ≤ p) (hpq : p < q) (hqb : q ≤ b) (hnn : ∀ x ∈ Icc a b, 0 ≤ F x)
    (hpos : ∀ x ∈ Ioo p q, 0 < F x) : 0 < ∫ x in a..b, F x := by
  have h1 : (∫ x in a..p, F x) + (∫ x in p..q, F x) + (∫ x in q..b, F x) = ∫ x in a..b, F x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
        (hF.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
        (hF.intervalIntegrable _ _)]
  rw [← h1]
  have h2 : 0 ≤ ∫ x in a..p, F x := intervalIntegral.integral_nonneg hap
    (fun x hx => hnn x ⟨hx.1, by linarith [hx.2]⟩)
  have h3 : 0 < ∫ x in p..q, F x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hF.intervalIntegrable _ _) hpos hpq
  have h4 : 0 ≤ ∫ x in q..b, F x := intervalIntegral.integral_nonneg hqb
    (fun x hx => hnn x ⟨by linarith [hx.1], hx.2⟩)
  linarith

/-- A spatial test function on `[a, b]` localised to `(p', q')`: nonnegative on `[a, b]`, positive
on `(p', q')` and zero on the rest of `[a, b]`. -/
structure Localized (a b p' q' : ℝ) (ψ : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Icc a b, 0 ≤ ψ x
  pos : ∀ x ∈ Ioo p' q', 0 < ψ x
  zero : ∀ x ∈ Icc a b, x ∉ Ioo p' q' → ψ x = 0

/-- Around an interior point where a continuous `g` is positive there is a closed square box,
of half-width below any prescribed `R > 0`, inside the rectangle, on which `g` is positive. -/
lemma exists_box {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) {T a b τ₀ ξ₀ R : ℝ}
    (hR : 0 < R) (hτ₀ : τ₀ ∈ Ioo 0 T) (hξ₀ : ξ₀ ∈ Ioo a b) (hpos : 0 < g τ₀ ξ₀) :
    ∃ ρ, 0 < ρ ∧ ρ < R ∧ ρ < τ₀ ∧ τ₀ + ρ < T ∧ a < ξ₀ - ρ ∧ ξ₀ + ρ < b ∧
      ∀ τ ∈ Icc (τ₀ - ρ) (τ₀ + ρ), ∀ ξ ∈ Icc (ξ₀ - ρ) (ξ₀ + ρ), 0 < g τ ξ := by
  have hev : ∀ᶠ z in 𝓝 (τ₀, ξ₀), 0 < Function.uncurry g z :=
    (hg.tendsto (τ₀, ξ₀)).eventually (lt_mem_nhds hpos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set m := min (min (min r R) (min τ₀ (T - τ₀))) (min (ξ₀ - a) (b - ξ₀)) with hm
  have hmpos : 0 < m := by
    simp only [hm, lt_min_iff]
    exact ⟨⟨⟨hr, hR⟩, hτ₀.1, by linarith [hτ₀.2]⟩, by linarith [hξ₀.1], by linarith [hξ₀.2]⟩
  have m1 : m ≤ r := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have m2 : m ≤ R := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have m3 : m ≤ τ₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m4 : m ≤ T - τ₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have m5 : m ≤ ξ₀ - a := (min_le_right _ _).trans (min_le_left _ _)
  have m6 : m ≤ b - ξ₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨m / 2, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro τ hτ ξ hξ
  have hd : dist (τ, ξ) (τ₀, ξ₀) < r := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ⟨by linarith [hξ.1], by linarith [hξ.2]⟩⟩
  exact hball hd

/-- A time bump times a localised spatial test function has positive pairing with `g` when `g`
is positive on the box. -/
lemma pairing_pos {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) {T a b τ₀ ξ₀ ρ : ℝ}
    (hρ : 0 < ρ) (h1 : ρ < τ₀) (h2 : τ₀ + ρ < T) (h3 : a < ξ₀ - ρ) (h4 : ξ₀ + ρ < b)
    (hbox : ∀ τ ∈ Icc (τ₀ - ρ) (τ₀ + ρ), ∀ ξ ∈ Icc (ξ₀ - ρ) (ξ₀ + ρ), 0 < g τ ξ)
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψ : Localized a b (ξ₀ - ρ) (ξ₀ + ρ) ψ) :
    0 < ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, g τ ξ * (bump (τ₀ - ρ) (τ₀ + ρ) τ * ψ ξ) := by
  set p := τ₀ - ρ; set q := τ₀ + ρ
  have hnn : ∀ τ, ∀ ξ ∈ Icc a b, 0 ≤ g τ ξ * (bump p q τ * ψ ξ) := by
    intro τ ξ hξ
    by_cases hτ : τ ∈ Ioo p q
    · by_cases hξ' : ξ ∈ Ioo (ξ₀ - ρ) (ξ₀ + ρ)
      · exact mul_nonneg (hbox τ (Ioo_subset_Icc_self hτ) ξ (Ioo_subset_Icc_self hξ')).le
          (mul_nonneg (bump_nonneg _ _ _) (hψ.nonneg ξ hξ))
      · rw [hψ.zero ξ hξ hξ']; simp
    · rw [bump_eq_zero (by linarith) hτ]; simp
  have hcg : Continuous (Function.uncurry fun τ ξ => g τ ξ * (bump p q τ * ψ ξ)) := by
    show Continuous (fun z : ℝ × ℝ => g z.1 z.2 * (bump p q z.1 * ψ z.2))
    exact hg.mul (((bump_contDiff p q).continuous.comp continuous_fst).mul
      (hψc.comp continuous_snd))
  apply integral_pos_of_nonneg_of_pos_on (cont_inner hcg a b) (p := p) (q := q)
    (by linarith) (by linarith) (by linarith)
  · intro τ _
    exact intervalIntegral.integral_nonneg (by linarith) (fun ξ hξ => hnn τ ξ hξ)
  · intro τ hτ
    apply integral_pos_of_nonneg_of_pos_on (cont_slice_right hcg τ) (p := ξ₀ - ρ) (q := ξ₀ + ρ)
      (by linarith) (by linarith) (by linarith) (fun ξ hξ => hnn τ ξ hξ)
    intro ξ hξ
    exact mul_pos (hbox τ (Ioo_subset_Icc_self hτ) ξ (Ioo_subset_Icc_self hξ))
      (mul_pos (bump_pos hτ) (hψ.pos ξ hξ))

/-- **Fundamental lemma**, for a class `Adm` of spatial test functions able to localise at every
interior point (radius below `R`).  A continuous `g` whose pairing with every product of a time
bump and an admissible test function vanishes is zero on the open rectangle. -/
theorem eq_zero_of_pairings {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) {T a b : ℝ}
    (Adm : (ℝ → ℝ) → Prop) {R : ℝ} (hR : 0 < R)
    (hsup : ∀ ξ₀ ρ, 0 < ρ → ρ < R → a < ξ₀ - ρ → ξ₀ + ρ < b →
      ∃ ψ, ContDiff ℝ 1 ψ ∧ Adm ψ ∧ Localized a b (ξ₀ - ρ) (ξ₀ + ρ) ψ)
    (h : ∀ p q ψ, 0 < p → p < q → q < T → ContDiff ℝ 1 ψ → Adm ψ →
      ∫ τ in (0:ℝ)..T, ∫ ξ in a..b, g τ ξ * (bump p q τ * ψ ξ) = 0) :
    ∀ τ ∈ Ioo 0 T, ∀ ξ ∈ Ioo a b, g τ ξ = 0 := by
  intro τ hτ ξ hξ
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hg' : Continuous (Function.uncurry fun τ ξ => -g τ ξ) := by
      show Continuous (fun z : ℝ × ℝ => -g z.1 z.2); exact hg.neg
    obtain ⟨ρ, h0, hρR, h1, h2, h3, h4, hbox⟩ := exists_box hg' hR hτ hξ (by linarith)
    obtain ⟨ψ, hψ, hadm, hloc⟩ := hsup ξ ρ h0 hρR h3 h4
    have hp := pairing_pos hg' h0 h1 h2 h3 h4 hbox hψ.continuous hloc
    have := h (τ - ρ) (τ + ρ) ψ (by linarith) (by linarith) h2 hψ hadm
    have e : ∫ t in (0:ℝ)..T, ∫ x in a..b, -g t x * (bump (τ - ρ) (τ + ρ) t * ψ x) =
        -∫ t in (0:ℝ)..T, ∫ x in a..b, g t x * (bump (τ - ρ) (τ + ρ) t * ψ x) := by
      rw [← intervalIntegral.integral_neg]
      congr 1; funext t
      rw [← intervalIntegral.integral_neg]
      congr 1; funext x; ring
    rw [e, this] at hp
    simp at hp
  · obtain ⟨ρ, h0, hρR, h1, h2, h3, h4, hbox⟩ := exists_box hg hR hτ hξ hgt
    obtain ⟨ψ, hψ, hadm, hloc⟩ := hsup ξ ρ h0 hρR h3 h4
    have hp := pairing_pos hg h0 h1 h2 h3 h4 hbox hψ.continuous hloc
    have := h (τ - ρ) (τ + ρ) ψ (by linarith) (by linarith) h2 hψ hadm
    linarith

/-- Fixed ends: the ordinary bump is admissible and localises. -/
lemma fixed_supplier {a b : ℝ} (ξ₀ ρ : ℝ) (hρ : 0 < ρ) (h3 : a < ξ₀ - ρ) (h4 : ξ₀ + ρ < b) :
    ∃ ψ, ContDiff ℝ 1 ψ ∧ (ψ a = 0 ∧ ψ b = 0) ∧ Localized a b (ξ₀ - ρ) (ξ₀ + ρ) ψ := by
  refine ⟨bump (ξ₀ - ρ) (ξ₀ + ρ), bump_contDiff _ _, ⟨?_, ?_⟩, ⟨fun x _ => bump_nonneg _ _ _,
    fun x hx => bump_pos hx, fun x _ hx => bump_eq_zero (by linarith) hx⟩⟩
  · exact bump_eq_zero (by linarith) (by simp only [mem_Ioo, not_and_or, not_lt]; left; linarith)
  · exact bump_eq_zero (by linarith) (by simp only [mem_Ioo, not_and_or, not_lt]; right; linarith)

/-- A `C^∞`, `2π`-periodic bump centred at `c`, positive exactly where `cos(θ - c) > cos ρ`. -/
noncomputable def cbump (c ρ : ℝ) (θ : ℝ) : ℝ := expNegInvGlue (Real.cos (θ - c) - Real.cos ρ)

lemma cbump_contDiff (c ρ : ℝ) : ContDiff ℝ 1 (cbump c ρ) := by
  unfold cbump
  have h : ContDiff ℝ 1 (fun θ : ℝ => Real.cos (θ - c) - Real.cos ρ) := by fun_prop
  exact (expNegInvGlue.contDiff (n := 1)).comp h

lemma cbump_periodic (c ρ θ : ℝ) : cbump c ρ (θ + 2 * Real.pi) = cbump c ρ θ := by
  unfold cbump
  rw [show θ + 2 * Real.pi - c = (θ - c) + 2 * Real.pi by ring, Real.cos_add_two_pi]

lemma cbump_localized {c ρ : ℝ} (hρ : 0 < ρ) (hρπ : ρ < Real.pi) (h3 : 0 < c - ρ)
    (h4 : c + ρ < 2 * Real.pi) : Localized 0 (2 * Real.pi) (c - ρ) (c + ρ) (cbump c ρ) := by
  refine ⟨fun x _ => expNegInvGlue.nonneg _, fun x hx => ?_, fun x hx hx' => ?_⟩
  · apply expNegInvGlue.pos_of_pos
    rw [sub_pos, ← Real.cos_abs (x - c)]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hρπ.le
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  · apply expNegInvGlue.zero_of_nonpos
    rw [sub_nonpos, ← Real.cos_abs (x - c)]
    have hge : ρ ≤ |x - c| := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx'
      rcases hx' with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hlt : |x - c| < 2 * Real.pi - ρ := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    rcases le_or_gt |x - c| Real.pi with hle | hgt
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hρ.le hle hge
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hρ.le (by linarith) (by linarith)

/-- Periodic loop: the cosine bump is admissible (periodic) and localises inside `(0, 2π)`. -/
lemma periodic_supplier (ξ₀ ρ : ℝ) (hρ : 0 < ρ) (hρπ : ρ < Real.pi) (h3 : 0 < ξ₀ - ρ)
    (h4 : ξ₀ + ρ < 2 * Real.pi) :
    ∃ ψ, ContDiff ℝ 1 ψ ∧ (∀ x, ψ (x + 2 * Real.pi) = ψ x) ∧
      Localized 0 (2 * Real.pi) (ξ₀ - ρ) (ξ₀ + ρ) ψ :=
  ⟨cbump ξ₀ ρ, cbump_contDiff _ _, cbump_periodic _ _, cbump_localized hρ hρπ h3 h4⟩

/-- Twisted loop: `sin(θ/2)` times the cosine bump is admissible (sign-reversing) and localises. -/
lemma twisted_supplier (ξ₀ ρ : ℝ) (hρ : 0 < ρ) (hρπ : ρ < Real.pi) (h3 : 0 < ξ₀ - ρ)
    (h4 : ξ₀ + ρ < 2 * Real.pi) :
    ∃ ψ, ContDiff ℝ 1 ψ ∧ (∀ x, ψ (x + 2 * Real.pi) = -ψ x) ∧
      Localized 0 (2 * Real.pi) (ξ₀ - ρ) (ξ₀ + ρ) ψ := by
  have hloc := cbump_localized hρ hρπ h3 h4
  refine ⟨fun θ => Real.sin (θ / 2) * cbump ξ₀ ρ θ, ?_, fun x => ?_, ⟨fun x hx => ?_,
    fun x hx => ?_, fun x hx hx' => ?_⟩⟩
  · have h1 : ContDiff ℝ 1 (fun θ : ℝ => Real.sin (θ / 2)) := by fun_prop
    exact h1.mul (cbump_contDiff ξ₀ ρ)
  · show Real.sin ((x + 2 * Real.pi) / 2) * cbump ξ₀ ρ (x + 2 * Real.pi) =
      -(Real.sin (x / 2) * cbump ξ₀ ρ x)
    rw [cbump_periodic, show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.sin_add_pi]
    ring
  · exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
      (by linarith [hx.2])) (hloc.nonneg x hx)
  · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2]))
      (hloc.pos x hx)
  · show Real.sin (x / 2) * cbump ξ₀ ρ x = 0
    rw [hloc.zero x hx hx']; ring

/-- **Euler equation from stationarity, general class.**  If the first variation of the action
vanishes along every product of a time bump and an admissible spatial test function, the
admissible class localises, and the boundary product `u_ξ ψ` agrees at the two ends for
admissible `ψ`, then `u_ττ = c₂ u_ξξ` on the open rectangle. -/
theorem euler_core (c₁ : ℝ) (hc₁ : c₁ ≠ 0) {c₂ : ℝ → ℝ} (hc₂ : Continuous c₂) (T a b : ℝ)
    (u : Field) (Adm : (ℝ → ℝ) → Prop) {R : ℝ} (hR : 0 < R)
    (hsup : ∀ ξ₀ ρ, 0 < ρ → ρ < R → a < ξ₀ - ρ → ξ₀ + ρ < b →
      ∃ ψ, ContDiff ℝ 1 ψ ∧ Adm ψ ∧ Localized a b (ξ₀ - ρ) (ξ₀ + ρ) ψ)
    (hbdry : ∀ ψ, Adm ψ → ∀ τ, u.dx τ b * ψ b = u.dx τ a * ψ a)
    (hstat : ∀ φ ψ (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ), φ 0 = 0 → φ T = 0 → Adm ψ →
      HasDerivAt (fun ε => action c₁ c₂ T a b (u.toTrial.addSmul (prodTrial φ ψ hφ hψ) ε))
        0 0) :
    ∀ τ ∈ Ioo 0 T, ∀ ξ ∈ Ioo a b, u.dtt τ ξ = c₂ τ * u.dxx τ ξ := by
  have hg : Continuous (Function.uncurry fun τ ξ => u.dtt τ ξ - c₂ τ * u.dxx τ ξ) := by
    show Continuous (fun z : ℝ × ℝ => u.dtt z.1 z.2 - c₂ z.1 * u.dxx z.1 z.2)
    exact u.cont_dtt.sub ((hc₂.comp continuous_fst).mul u.cont_dxx)
  have key := eq_zero_of_pairings hg (T := T) (a := a) (b := b) Adm hR hsup (by
    intro p q ψ h1 h2 h3 hψ hadm
    let δ := prodTrial (bump p q) ψ (bump_contDiff p q) hψ
    have z0 : ∀ ξ, δ.val 0 ξ = 0 := fun ξ => by
      show bump p q 0 * ψ ξ = 0
      rw [bump_eq_zero h2.le (by simp only [mem_Ioo, not_and_or, not_lt]; left; linarith)]; simp
    have zT : ∀ ξ, δ.val T ξ = 0 := fun ξ => by
      show bump p q T * ψ ξ = 0
      rw [bump_eq_zero h2.le (by simp only [mem_Ioo, not_and_or, not_lt]; right; linarith)]; simp
    have hbd : ∀ τ, u.dx τ b * δ.val τ b = u.dx τ a * δ.val τ a := fun τ => by
      show u.dx τ b * (bump p q τ * ψ b) = u.dx τ a * (bump p q τ * ψ a)
      have := hbdry ψ hadm τ
      calc u.dx τ b * (bump p q τ * ψ b) = bump p q τ * (u.dx τ b * ψ b) := by ring
        _ = bump p q τ * (u.dx τ a * ψ a) := by rw [this]
        _ = u.dx τ a * (bump p q τ * ψ a) := by ring
    have hv := firstVariation c₁ hc₂ T a b u δ z0 zT hbd
    have hφ0 : bump p q 0 = 0 :=
      bump_eq_zero h2.le (by simp only [mem_Ioo, not_and_or, not_lt]; left; linarith)
    have hφT : bump p q T = 0 :=
      bump_eq_zero h2.le (by simp only [mem_Ioo, not_and_or, not_lt]; right; linarith)
    have h0 := (hstat (bump p q) ψ (bump_contDiff p q) hψ hφ0 hφT hadm).unique hv
    have : (∫ τ in (0:ℝ)..T, ∫ ξ in a..b, (u.dtt τ ξ - c₂ τ * u.dxx τ ξ) * δ.val τ ξ) = 0 := by
      rcases mul_eq_zero.1 h0.symm with h | h
      · exact absurd (neg_eq_zero.1 h) hc₁
      · exact h
    exact this)
  intro τ hτ ξ hξ
  have := key τ hτ ξ hξ
  linarith

/-- **Euler equation, fixed ends** (Q, F): stationarity under every trial vanishing at both clock
endpoints and both spatial ends gives `u_ττ = c₂ u_ξξ` in the interior. -/
theorem euler_fixed (c₁ : ℝ) (hc₁ : c₁ ≠ 0) {c₂ : ℝ → ℝ} (hc₂ : Continuous c₂)
    (T a b : ℝ) (u : Field)
    (hstat : ∀ δ : Trial, (∀ ξ, δ.val 0 ξ = 0) → (∀ ξ, δ.val T ξ = 0) →
      (∀ τ, δ.val τ a = 0) → (∀ τ, δ.val τ b = 0) →
      HasDerivAt (fun ε => action c₁ c₂ T a b (u.toTrial.addSmul δ ε)) 0 0) :
    ∀ τ ∈ Ioo 0 T, ∀ ξ ∈ Ioo a b, u.dtt τ ξ = c₂ τ * u.dxx τ ξ := by
  refine euler_core c₁ hc₁ hc₂ T a b u (fun ψ => ψ a = 0 ∧ ψ b = 0) one_pos
    (fun ξ₀ ρ h0 _ h3 h4 => fixed_supplier ξ₀ ρ h0 h3 h4)
    (fun ψ hψ τ => by rw [hψ.1, hψ.2]; ring) (fun φ ψ hφ hψ hφ0 hφT hadm => hstat _ ?_ ?_ ?_ ?_)
  · intro ξ; show φ 0 * ψ ξ = 0; rw [hφ0]; ring
  · intro ξ; show φ T * ψ ξ = 0; rw [hφT]; ring
  · intro τ; show φ τ * ψ a = 0; rw [hadm.1]; ring
  · intro τ; show φ τ * ψ b = 0; rw [hadm.2]; ring

/-- **Euler equation, periodic loop** (I, G, E): for a `2π`-periodic field, stationarity under every
`2π`-periodic trial vanishing at both clock endpoints gives `u_ττ = c₂ u_θθ` in the interior. -/
theorem euler_periodic (c₁ : ℝ) (hc₁ : c₁ ≠ 0) {c₂ : ℝ → ℝ} (hc₂ : Continuous c₂) (T : ℝ)
    (u : Field) (hu : ∀ τ θ, u.val τ (θ + 2 * Real.pi) = u.val τ θ)
    (hstat : ∀ δ : Trial, (∀ τ θ, δ.val τ (θ + 2 * Real.pi) = δ.val τ θ) →
      (∀ θ, δ.val 0 θ = 0) → (∀ θ, δ.val T θ = 0) →
      HasDerivAt (fun ε => action c₁ c₂ T 0 (2 * Real.pi) (u.toTrial.addSmul δ ε)) 0 0) :
    ∀ τ ∈ Ioo 0 T, ∀ θ ∈ Ioo 0 (2 * Real.pi), u.dtt τ θ = c₂ τ * u.dxx τ θ := by
  refine euler_core c₁ hc₁ hc₂ T 0 (2 * Real.pi) u (fun ψ => ∀ x, ψ (x + 2 * Real.pi) = ψ x)
    Real.pi_pos (fun ξ₀ ρ h0 hR h3 h4 => periodic_supplier ξ₀ ρ h0 hR h3 h4) ?_
    (fun φ ψ hφ hψ hφ0 hφT hadm => hstat _ ?_ ?_ ?_)
  · intro ψ hψ τ
    have h1 : u.dx τ (0 + 2 * Real.pi) = u.dx τ 0 := by
      have k1 : HasDerivAt (fun x => u.val τ (x + 2 * Real.pi)) (u.dx τ (0 + 2 * Real.pi)) 0 :=
        (u.has_dx τ (0 + 2 * Real.pi)).comp_add_const 0 (2 * Real.pi)
      have k2 : (fun x => u.val τ (x + 2 * Real.pi)) = fun x => u.val τ x :=
        funext fun x => hu τ x
      rw [k2] at k1
      exact k1.unique (u.has_dx τ 0)
    have h2 := hψ 0
    simp only [zero_add] at h1 h2
    rw [h1, h2]
  · intro τ θ; show φ τ * ψ (θ + 2 * Real.pi) = φ τ * ψ θ; rw [hadm θ]
  · intro θ; show φ 0 * ψ θ = 0; rw [hφ0]; ring
  · intro θ; show φ T * ψ θ = 0; rw [hφT]; ring

/-! ## Boundary behaviour: fixed, periodic and twisted ends -/

/-- The derivative of a `2π`-periodic coordinate slice is `2π`-periodic. -/
lemma dx_periodic (w : Trial) (P : ℝ) (hper : ∀ τ ξ, w.val τ (ξ + P) = w.val τ ξ) (τ ξ : ℝ) :
    w.dx τ (ξ + P) = w.dx τ ξ := by
  have h1 : HasDerivAt (fun x => w.val τ (x + P)) (w.dx τ (ξ + P)) ξ :=
    (w.has_dx τ (ξ + P)).comp_add_const ξ P
  have h2 : (fun x => w.val τ (x + P)) = fun x => w.val τ x := funext fun x => hper τ x
  rw [h2] at h1
  exact h1.unique (w.has_dx τ ξ)

/-- The derivative of a sign-reversing (twisted) slice is sign-reversing. -/
lemma dx_twisted (w : Trial) (P : ℝ) (htw : ∀ τ ξ, w.val τ (ξ + P) = -w.val τ ξ) (τ ξ : ℝ) :
    w.dx τ (ξ + P) = -w.dx τ ξ := by
  have h1 : HasDerivAt (fun x => w.val τ (x + P)) (w.dx τ (ξ + P)) ξ :=
    (w.has_dx τ (ξ + P)).comp_add_const ξ P
  have h2 : (fun x => w.val τ (x + P)) = fun x => -w.val τ x := funext fun x => htw τ x
  rw [h2] at h1
  exact h1.unique (w.has_dx τ ξ).neg

/-- `C.VAR`, C329: boundary products of two twisted factors are periodic. -/
theorem twisted_product_periodic {f g : ℝ → ℝ} {P : ℝ} (hf : ∀ x, f (x + P) = -f x)
    (hg : ∀ x, g (x + P) = -g x) (x : ℝ) : f (x + P) * g (x + P) = f x * g x := by
  rw [hf, hg]; ring

lemma boundary_periodic (u : Field) (δ : Trial) (P : ℝ)
    (hu : ∀ τ ξ, u.val τ (ξ + P) = u.val τ ξ) (hδ : ∀ τ ξ, δ.val τ (ξ + P) = δ.val τ ξ) (τ : ℝ) :
    u.dx τ P * δ.val τ P = u.dx τ 0 * δ.val τ 0 := by
  have h1 := dx_periodic u.toTrial P hu τ 0
  have h2 := hδ τ 0
  simp only [zero_add] at h1 h2
  rw [h1, h2]

lemma boundary_twisted (u : Field) (δ : Trial) (P : ℝ)
    (hu : ∀ τ ξ, u.val τ (ξ + P) = -u.val τ ξ) (hδ : ∀ τ ξ, δ.val τ (ξ + P) = -δ.val τ ξ)
    (τ : ℝ) : u.dx τ P * δ.val τ P = u.dx τ 0 * δ.val τ 0 := by
  have h1 := dx_twisted u.toTrial P hu τ 0
  have h2 := hδ τ 0
  simp only [zero_add] at h1 h2
  rw [h1, h2]; ring

/-- The velocity derivative of the quadratic Lagrangian density `c/2 (w² - k g²)` is `c w`:
the canonical momentum density (`π = α u_τ` for Q, `p_n = 𝓘 r_n` for F, `π = κ u_τ` for I and G,
`P_E = κ_E w_t` for E). -/
theorem momentum_density (c k g w : ℝ) :
    HasDerivAt (fun y => c / 2 * (y ^ 2 - k * g ^ 2)) (c * w) w := by
  have := ((hasDerivAt_pow 2 w).sub_const (k * g ^ 2)).const_mul (c / 2)
  convert this using 1
  push_cast; ring

/-! ## Slice identities used by the conservation laws -/

/-- The time derivative of a twisted field is twisted. -/
lemma dt_twisted (w : Trial) (P : ℝ) (htw : ∀ τ ξ, w.val τ (ξ + P) = -w.val τ ξ) (τ ξ : ℝ) :
    w.dt τ (ξ + P) = -w.dt τ ξ := by
  have h1 := w.has_dt τ (ξ + P)
  have h2 : (fun t => w.val t (ξ + P)) = fun t => -w.val t ξ := funext fun t => htw t ξ
  rw [h2] at h1
  exact h1.unique (w.has_dt τ ξ).neg

/-- The time derivative of a periodic field is periodic. -/
lemma dt_periodic (w : Trial) (P : ℝ) (hper : ∀ τ ξ, w.val τ (ξ + P) = w.val τ ξ) (τ ξ : ℝ) :
    w.dt τ (ξ + P) = w.dt τ ξ := by
  have h1 := w.has_dt τ (ξ + P)
  have h2 : (fun t => w.val t (ξ + P)) = fun t => w.val t ξ := funext fun t => hper t ξ
  rw [h2] at h1
  exact h1.unique (w.has_dt τ ξ)

/-- A fixed end has zero velocity. -/
lemma dt_fixed (w : Trial) (x₀ : ℝ) (h : ∀ τ, w.val τ x₀ = 0) (τ : ℝ) : w.dt τ x₀ = 0 := by
  have h1 := w.has_dt τ x₀
  have h2 : (fun t => w.val t x₀) = fun _ => (0:ℝ) := funext h
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const τ 0)

/-- `∫ₐᵇ g g' = (g(b)² - g(a)²)/2`. -/
lemma integral_mul_self_deriv {g g' : ℝ → ℝ} {a b : ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') : ∫ x in a..b, g x * g' x = (g b ^ 2 - g a ^ 2) / 2 := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ => hg x) (fun x _ => hg x) (hg'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)
  have hc : ∫ x in a..b, g' x * g x = ∫ x in a..b, g x * g' x := by
    congr 1; funext x; ring
  rw [hc] at h
  linarith

/-! ## Q · the electric interval (Q235-252) -/

/-- `Q.VAR`, Q241: `S_Q = (α/2) ∫₀ᵀ dτ ∫₀ᴸ (|u̇|² − v²|u′|²) dξ` for the two real components of the
wave in the oriented value plane. -/
noncomputable def electricAction (α v T L : ℝ) (u₁ u₂ : Trial) : ℝ :=
  α / 2 * ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L,
    ((u₁.dt τ ξ ^ 2 + u₂.dt τ ξ ^ 2) - v ^ 2 * (u₁.dx τ ξ ^ 2 + u₂.dx τ ξ ^ 2))

lemma electricAction_eq (α v T L : ℝ) (u₁ u₂ : Trial) :
    electricAction α v T L u₁ u₂ =
      action α (fun _ => v ^ 2) T 0 L u₁ + action α (fun _ => v ^ 2) T 0 L u₂ := by
  have c1 : Continuous (Function.uncurry fun τ ξ => u₁.dt τ ξ ^ 2 - v ^ 2 * u₁.dx τ ξ ^ 2) := by
    show Continuous (fun z : ℝ × ℝ => u₁.dt z.1 z.2 ^ 2 - v ^ 2 * u₁.dx z.1 z.2 ^ 2)
    exact (u₁.cont_dt.pow 2).sub (continuous_const.mul (u₁.cont_dx.pow 2))
  have c2 : Continuous (Function.uncurry fun τ ξ => u₂.dt τ ξ ^ 2 - v ^ 2 * u₂.dx τ ξ ^ 2) := by
    show Continuous (fun z : ℝ × ℝ => u₂.dt z.1 z.2 ^ 2 - v ^ 2 * u₂.dx z.1 z.2 ^ 2)
    exact (u₂.cont_dt.pow 2).sub (continuous_const.mul (u₂.cont_dx.pow 2))
  unfold electricAction action
  rw [← mul_add, ← iint_add c1 c2]
  congr 1; congr 1; funext τ; congr 1; funext ξ; ring

/-- `Q.VAR`, Q245-246: variation with fixed spatial ends and time endpoints gives the interior
variation `−α ∫∫ (ü − v² u″)·δu dξ dτ`. -/
theorem electric_variation (α v T L : ℝ) (u₁ u₂ : Field) (δ₁ δ₂ : Trial)
    (h₁0 : ∀ ξ, δ₁.val 0 ξ = 0) (h₁T : ∀ ξ, δ₁.val T ξ = 0)
    (h₂0 : ∀ ξ, δ₂.val 0 ξ = 0) (h₂T : ∀ ξ, δ₂.val T ξ = 0)
    (e₁0 : ∀ τ, δ₁.val τ 0 = 0) (e₁L : ∀ τ, δ₁.val τ L = 0)
    (e₂0 : ∀ τ, δ₂.val τ 0 = 0) (e₂L : ∀ τ, δ₂.val τ L = 0) :
    HasDerivAt
      (fun ε => electricAction α v T L (u₁.toTrial.addSmul δ₁ ε) (u₂.toTrial.addSmul δ₂ ε))
      (-α * ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L,
        ((u₁.dtt τ ξ - v ^ 2 * u₁.dxx τ ξ) * δ₁.val τ ξ +
          (u₂.dtt τ ξ - v ^ 2 * u₂.dxx τ ξ) * δ₂.val τ ξ)) 0 := by
  have hv1 := firstVariation α (c₂ := fun _ => v ^ 2) continuous_const T 0 L u₁ δ₁ h₁0 h₁T
    (fun τ => by rw [e₁0 τ, e₁L τ]; ring)
  have hv2 := firstVariation α (c₂ := fun _ => v ^ 2) continuous_const T 0 L u₂ δ₂ h₂0 h₂T
    (fun τ => by rw [e₂0 τ, e₂L τ]; ring)
  have hsum := hv1.add hv2
  have c1 : Continuous (Function.uncurry fun τ ξ =>
      (u₁.dtt τ ξ - v ^ 2 * u₁.dxx τ ξ) * δ₁.val τ ξ) := by
    show Continuous (fun z : ℝ × ℝ => (u₁.dtt z.1 z.2 - v ^ 2 * u₁.dxx z.1 z.2) * δ₁.val z.1 z.2)
    exact (u₁.cont_dtt.sub (continuous_const.mul u₁.cont_dxx)).mul δ₁.cont_val
  have c2 : Continuous (Function.uncurry fun τ ξ =>
      (u₂.dtt τ ξ - v ^ 2 * u₂.dxx τ ξ) * δ₂.val τ ξ) := by
    show Continuous (fun z : ℝ × ℝ => (u₂.dtt z.1 z.2 - v ^ 2 * u₂.dxx z.1 z.2) * δ₂.val z.1 z.2)
    exact (u₂.cont_dtt.sub (continuous_const.mul u₂.cont_dxx)).mul δ₂.cont_val
  rw [iint_add c1 c2]
  have hf : (fun ε => electricAction α v T L (u₁.toTrial.addSmul δ₁ ε)
      (u₂.toTrial.addSmul δ₂ ε)) = fun ε =>
      action α (fun _ => v ^ 2) T 0 L (u₁.toTrial.addSmul δ₁ ε) +
        action α (fun _ => v ^ 2) T 0 L (u₂.toTrial.addSmul δ₂ ε) := by
    funext ε; exact electricAction_eq α v T L _ _
  rw [hf]
  convert hsum using 1
  ring

/-- The zero trial. -/
def Trial.zero : Trial where
  val _ _ := 0
  dt _ _ := 0
  dx _ _ := 0
  has_dt _ _ := hasDerivAt_const _ _
  has_dx _ _ := hasDerivAt_const _ _
  cont_val := continuous_const
  cont_dt := continuous_const
  cont_dx := continuous_const

lemma action_addSmul_zero (c₁ : ℝ) (c₂ : ℝ → ℝ) (T a b : ℝ) (u : Trial) (ε : ℝ) :
    action c₁ c₂ T a b (u.addSmul Trial.zero ε) = action c₁ c₂ T a b u := by
  simp [action, Trial.addSmul, Trial.zero]

/-- `Q.VAR`, Q246: stationarity of `S_Q` under all variations vanishing on the boundary of the
rectangle gives `ü = v² u″` in the interior, componentwise. -/
theorem electric_euler (α v T L : ℝ) (hα : α ≠ 0) (u₁ u₂ : Field)
    (hstat : ∀ δ₁ δ₂ : Trial, (∀ ξ, δ₁.val 0 ξ = 0) → (∀ ξ, δ₁.val T ξ = 0) →
      (∀ ξ, δ₂.val 0 ξ = 0) → (∀ ξ, δ₂.val T ξ = 0) →
      (∀ τ, δ₁.val τ 0 = 0) → (∀ τ, δ₁.val τ L = 0) →
      (∀ τ, δ₂.val τ 0 = 0) → (∀ τ, δ₂.val τ L = 0) →
      HasDerivAt (fun ε => electricAction α v T L (u₁.toTrial.addSmul δ₁ ε)
        (u₂.toTrial.addSmul δ₂ ε)) 0 0) :
    ∀ τ ∈ Ioo 0 T, ∀ ξ ∈ Ioo 0 L,
      u₁.dtt τ ξ = v ^ 2 * u₁.dxx τ ξ ∧ u₂.dtt τ ξ = v ^ 2 * u₂.dxx τ ξ := by
  have z : ∀ ξ, Trial.zero.val 0 ξ = 0 := fun _ => rfl
  have zz : ∀ τ ξ, Trial.zero.val τ ξ = 0 := fun _ _ => rfl
  have E1 := euler_fixed α hα continuous_const T 0 L u₁ (fun δ h0 hT ha hb => by
    have := hstat δ Trial.zero h0 hT z (fun ξ => zz T ξ) ha hb (fun τ => zz τ 0) (fun τ => zz τ L)
    have hf : (fun ε => electricAction α v T L (u₁.toTrial.addSmul δ ε)
        (u₂.toTrial.addSmul Trial.zero ε)) = fun ε =>
        action α (fun _ => v ^ 2) T 0 L (u₁.toTrial.addSmul δ ε) +
          action α (fun _ => v ^ 2) T 0 L u₂.toTrial := by
      funext ε; rw [electricAction_eq, action_addSmul_zero]
    rw [hf] at this
    simpa using this.add_const (-(action α (fun _ => v ^ 2) T 0 L u₂.toTrial)))
  have E2 := euler_fixed α hα continuous_const T 0 L u₂ (fun δ h0 hT ha hb => by
    have := hstat Trial.zero δ z (fun ξ => zz T ξ) h0 hT (fun τ => zz τ 0) (fun τ => zz τ L) ha hb
    have hf : (fun ε => electricAction α v T L (u₁.toTrial.addSmul Trial.zero ε)
        (u₂.toTrial.addSmul δ ε)) = fun ε =>
        action α (fun _ => v ^ 2) T 0 L u₁.toTrial +
          action α (fun _ => v ^ 2) T 0 L (u₂.toTrial.addSmul δ ε) := by
      funext ε; rw [electricAction_eq, action_addSmul_zero]
    rw [hf] at this
    simpa using this.const_add (-(action α (fun _ => v ^ 2) T 0 L u₁.toTrial)))
  exact fun τ hτ ξ hξ => ⟨E1 τ hτ ξ hξ, E2 τ hτ ξ hξ⟩

/-- `Q.VAR`, Q248: the isolated circulation `J_Q(τ) = α ∫₀ᴸ ε(u, u̇) dξ`,
`ε(x, y) = x₁y₂ − x₂y₁`. -/
noncomputable def electricJ (α L : ℝ) (u₁ u₂ : Trial) (τ : ℝ) : ℝ :=
  α * ∫ ξ in (0:ℝ)..L, (u₁.val τ ξ * u₂.dt τ ξ - u₂.val τ ξ * u₁.dt τ ξ)

/-- `Q.VAR`, Q248-251: on a smooth solution with fixed ends, `J̇_Q = α v² [ε(u, u′)]₀ᴸ = 0`. -/
theorem electricJ_hasDerivAt_zero (α v L : ℝ) (u₁ u₂ : Field)
    (hw₁ : ∀ τ ξ, u₁.dtt τ ξ = v ^ 2 * u₁.dxx τ ξ) (hw₂ : ∀ τ ξ, u₂.dtt τ ξ = v ^ 2 * u₂.dxx τ ξ)
    (h₁0 : ∀ τ, u₁.val τ 0 = 0) (h₁L : ∀ τ, u₁.val τ L = 0)
    (h₂0 : ∀ τ, u₂.val τ 0 = 0) (h₂L : ∀ τ, u₂.val τ L = 0) (τ : ℝ) :
    HasDerivAt (electricJ α L u₁.toTrial u₂.toTrial) 0 τ := by
  have hF : Continuous (Function.uncurry fun τ ξ =>
      u₁.val τ ξ * u₂.dt τ ξ - u₂.val τ ξ * u₁.dt τ ξ) := by
    show Continuous (fun z : ℝ × ℝ =>
      u₁.val z.1 z.2 * u₂.dt z.1 z.2 - u₂.val z.1 z.2 * u₁.dt z.1 z.2)
    exact (u₁.cont_val.mul u₂.cont_dt).sub (u₂.cont_val.mul u₁.cont_dt)
  have hF' : Continuous (Function.uncurry fun τ ξ =>
      (u₁.dt τ ξ * u₂.dt τ ξ + u₁.val τ ξ * u₂.dtt τ ξ) -
        (u₂.dt τ ξ * u₁.dt τ ξ + u₂.val τ ξ * u₁.dtt τ ξ)) := by
    show Continuous (fun z : ℝ × ℝ =>
      (u₁.dt z.1 z.2 * u₂.dt z.1 z.2 + u₁.val z.1 z.2 * u₂.dtt z.1 z.2) -
        (u₂.dt z.1 z.2 * u₁.dt z.1 z.2 + u₂.val z.1 z.2 * u₁.dtt z.1 z.2))
    exact ((u₁.cont_dt.mul u₂.cont_dt).add (u₁.cont_val.mul u₂.cont_dtt)).sub
      ((u₂.cont_dt.mul u₁.cont_dt).add (u₂.cont_val.mul u₁.cont_dtt))
  have hd := hasDerivAt_integral_of_continuous (a := 0) (b := L) hF hF'
    (fun τ ξ => ((u₁.has_dt τ ξ).mul (u₂.has_dtt τ ξ)).sub ((u₂.has_dt τ ξ).mul (u₁.has_dtt τ ξ)))
    τ
  -- the derivative integral vanishes
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (u := fun x => u₁.val τ x) (v := fun x => u₂.dx τ x) (u' := fun x => u₁.dx τ x)
    (v' := fun x => u₂.dxx τ x) (fun x _ => u₁.has_dx τ x) (fun x _ => u₂.has_dxx τ x)
    ((cont_slice_right u₁.cont_dx τ).intervalIntegrable _ _)
    ((cont_slice_right u₂.cont_dxx τ).intervalIntegrable _ _)
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (u := fun x => u₂.val τ x) (v := fun x => u₁.dx τ x) (u' := fun x => u₂.dx τ x)
    (v' := fun x => u₁.dxx τ x) (fun x _ => u₂.has_dx τ x) (fun x _ => u₁.has_dxx τ x)
    ((cont_slice_right u₂.cont_dx τ).intervalIntegrable _ _)
    ((cont_slice_right u₁.cont_dxx τ).intervalIntegrable _ _)
  simp only [h₁0, h₁L, h₂0, h₂L, zero_mul, sub_zero, zero_sub] at ibp1 ibp2
  have hzero : ∫ ξ in (0:ℝ)..L, ((u₁.dt τ ξ * u₂.dt τ ξ + u₁.val τ ξ * u₂.dtt τ ξ) -
      (u₂.dt τ ξ * u₁.dt τ ξ + u₂.val τ ξ * u₁.dtt τ ξ)) = 0 := by
    have e : (fun ξ => (u₁.dt τ ξ * u₂.dt τ ξ + u₁.val τ ξ * u₂.dtt τ ξ) -
        (u₂.dt τ ξ * u₁.dt τ ξ + u₂.val τ ξ * u₁.dtt τ ξ)) =
        fun ξ => v ^ 2 * (u₁.val τ ξ * u₂.dxx τ ξ - u₂.val τ ξ * u₁.dxx τ ξ) := by
      funext ξ; rw [hw₁, hw₂]; ring
    rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((cont_slice_right (cont_mul2 u₁.cont_val u₂.cont_dxx) τ).intervalIntegrable _ _)
      ((cont_slice_right (cont_mul2 u₂.cont_val u₁.cont_dxx) τ).intervalIntegrable _ _)]
    have hc : ∫ x in (0:ℝ)..L, u₂.dx τ x * u₁.dx τ x = ∫ x in (0:ℝ)..L, u₁.dx τ x * u₂.dx τ x := by
      congr 1; funext x; ring
    rw [ibp1, ibp2, hc]; ring
  rw [hzero] at hd
  unfold electricJ
  simpa using hd.const_mul α

/-! ## C · the twisted colour loop (C319-369) -/

/-- `C.VAR`, C327-329: `S_C = (M/2) ∫dτ ∫ (p² − ν² w_θ²) dμ` with `dμ = dθ/(2π)` on `[0, 2π]`,
together with the work term `∫dτ ∫ f w dμ` of a prescribed drive `f`. -/
noncomputable def colourAction (M ν T : ℝ) (f : ℝ → ℝ → ℝ) (w : Trial) : ℝ :=
  action (M / (2 * Real.pi)) (fun _ => ν ^ 2) T 0 (2 * Real.pi) w +
    1 / (2 * Real.pi) * ∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi), f τ θ * w.val τ θ

/-- `C.VAR`, C329: for twisted `w, δ` (`w(θ + 2π) = −w(θ)`) vanishing at the clock endpoints, the
first variation of the driven colour action is `−(1/2π) ∫∫ (M(w_ττ − ν² w_θθ) − f) δ`. -/
theorem colour_variation (M ν T : ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (w : Field) (δ : Trial)
    (hw : ∀ τ θ, w.val τ (θ + 2 * Real.pi) = -w.val τ θ)
    (hδ : ∀ τ θ, δ.val τ (θ + 2 * Real.pi) = -δ.val τ θ)
    (hT0 : ∀ θ, δ.val 0 θ = 0) (hTT : ∀ θ, δ.val T θ = 0) :
    HasDerivAt (fun ε => colourAction M ν T f (w.toTrial.addSmul δ ε))
      (-(1 / (2 * Real.pi)) * ∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi),
        (M * (w.dtt τ θ - ν ^ 2 * w.dxx τ θ) - f τ θ) * δ.val τ θ) 0 := by
  have hv := firstVariation (M / (2 * Real.pi)) (c₂ := fun _ => ν ^ 2) continuous_const T 0
    (2 * Real.pi) w δ hT0 hTT
    (boundary_twisted w δ (2 * Real.pi) hw hδ)
  have cfw : Continuous (Function.uncurry fun τ θ => f τ θ * w.val τ θ) := by
    show Continuous (fun z : ℝ × ℝ => f z.1 z.2 * w.val z.1 z.2); exact hf.mul w.cont_val
  have cfd : Continuous (Function.uncurry fun τ θ => f τ θ * δ.val τ θ) := by
    show Continuous (fun z : ℝ × ℝ => f z.1 z.2 * δ.val z.1 z.2); exact hf.mul δ.cont_val
  have hlin : ∀ ε, (∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi),
      f τ θ * (w.toTrial.addSmul δ ε).val τ θ) =
      (∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi), f τ θ * w.val τ θ) +
        ε * ∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi), f τ θ * δ.val τ θ := by
    intro ε
    have c3 : Continuous (Function.uncurry fun τ θ => ε * (f τ θ * δ.val τ θ)) := by
      show Continuous (fun z : ℝ × ℝ => ε * (f z.1 z.2 * δ.val z.1 z.2))
      exact continuous_const.mul cfd
    rw [← iint_const_mul, ← iint_add cfw c3]
    congr 1; funext τ; congr 1; funext θ
    simp only [Trial.addSmul]; ring
  have hdrive : HasDerivAt (fun ε => 1 / (2 * Real.pi) * ∫ τ in (0:ℝ)..T,
      ∫ θ in (0:ℝ)..(2 * Real.pi), f τ θ * (w.toTrial.addSmul δ ε).val τ θ)
      (1 / (2 * Real.pi) * ∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi), f τ θ * δ.val τ θ) 0 := by
    simp_rw [hlin]
    have := ((hasDerivAt_id (0:ℝ)).mul_const (∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi),
      f τ θ * δ.val τ θ)).const_add (∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi),
      f τ θ * w.val τ θ)
    have := this.const_mul (1 / (2 * Real.pi))
    simpa using this
  have htot := hv.add hdrive
  have cA : Continuous (Function.uncurry fun τ θ => (w.dtt τ θ - ν ^ 2 * w.dxx τ θ) * δ.val τ θ) := by
    show Continuous (fun z : ℝ × ℝ => (w.dtt z.1 z.2 - ν ^ 2 * w.dxx z.1 z.2) * δ.val z.1 z.2)
    exact (w.cont_dtt.sub (continuous_const.mul w.cont_dxx)).mul δ.cont_val
  have cMA : Continuous (Function.uncurry fun τ θ =>
      M * ((w.dtt τ θ - ν ^ 2 * w.dxx τ θ) * δ.val τ θ)) := by
    show Continuous (fun z : ℝ × ℝ => M * ((w.dtt z.1 z.2 - ν ^ 2 * w.dxx z.1 z.2) * δ.val z.1 z.2))
    exact continuous_const.mul cA
  have hsplit : ∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi),
      (M * (w.dtt τ θ - ν ^ 2 * w.dxx τ θ) - f τ θ) * δ.val τ θ =
      M * (∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi),
        (w.dtt τ θ - ν ^ 2 * w.dxx τ θ) * δ.val τ θ) -
        ∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi), f τ θ * δ.val τ θ := by
    rw [← iint_const_mul, ← iint_sub cMA cfd]
    congr 1; funext τ; congr 1; funext θ; ring
  unfold colourAction
  rw [hsplit]
  convert htot using 1
  field_simp
  ring

/-- `C.VAR`, C329: stationarity of the driven colour action under every twisted variation that
vanishes at the two clock endpoints gives `M (w_ττ − ν² w_θθ) = f` in the interior. -/
theorem colour_euler (M ν T : ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (w : Field) (hw : ∀ τ θ, w.val τ (θ + 2 * Real.pi) = -w.val τ θ)
    (hstat : ∀ δ : Trial, (∀ τ θ, δ.val τ (θ + 2 * Real.pi) = -δ.val τ θ) →
      (∀ θ, δ.val 0 θ = 0) → (∀ θ, δ.val T θ = 0) →
      HasDerivAt (fun ε => colourAction M ν T f (w.toTrial.addSmul δ ε)) 0 0) :
    ∀ τ ∈ Ioo 0 T, ∀ θ ∈ Ioo 0 (2 * Real.pi), M * (w.dtt τ θ - ν ^ 2 * w.dxx τ θ) = f τ θ := by
  have hg : Continuous (Function.uncurry fun τ θ =>
      M * (w.dtt τ θ - ν ^ 2 * w.dxx τ θ) - f τ θ) := by
    show Continuous (fun z : ℝ × ℝ => M * (w.dtt z.1 z.2 - ν ^ 2 * w.dxx z.1 z.2) - f z.1 z.2)
    exact (continuous_const.mul (w.cont_dtt.sub (continuous_const.mul w.cont_dxx))).sub hf
  have key := eq_zero_of_pairings hg (T := T) (a := 0) (b := 2 * Real.pi)
    (fun ψ => ∀ x, ψ (x + 2 * Real.pi) = -ψ x) Real.pi_pos
    (fun ξ₀ ρ h0 hR h3 h4 => twisted_supplier ξ₀ ρ h0 hR h3 h4) (by
      intro p q ψ h1 h2 h3 hψ hadm
      let δ := prodTrial (bump p q) ψ (bump_contDiff p q) hψ
      have htw : ∀ τ θ, δ.val τ (θ + 2 * Real.pi) = -δ.val τ θ := fun τ θ => by
        show bump p q τ * ψ (θ + 2 * Real.pi) = -(bump p q τ * ψ θ); rw [hadm θ]; ring
      have z0 : ∀ θ, δ.val 0 θ = 0 := fun θ => by
        show bump p q 0 * ψ θ = 0
        rw [bump_eq_zero h2.le (by simp only [mem_Ioo, not_and_or, not_lt]; left; linarith)]
        simp
      have zT : ∀ θ, δ.val T θ = 0 := fun θ => by
        show bump p q T * ψ θ = 0
        rw [bump_eq_zero h2.le (by simp only [mem_Ioo, not_and_or, not_lt]; right; linarith)]
        simp
      have hv := colour_variation M ν T f hf w δ hw htw z0 zT
      have h0 := (hstat δ htw z0 zT).unique hv
      have hpi : (1 / (2 * Real.pi)) ≠ 0 := by positivity
      have : (∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi),
          (M * (w.dtt τ θ - ν ^ 2 * w.dxx τ θ) - f τ θ) * δ.val τ θ) = 0 := by
        rcases mul_eq_zero.1 h0.symm with h | h
        · exact absurd (neg_eq_zero.1 h) hpi
        · exact h
      exact this)
  intro τ hτ θ hθ
  have := key τ hτ θ hθ
  linarith

/-- `C.VAR`, C346: energy `E = (M/2) ∫ (p² + ν² w_θ²) dμ` of the colour loop, `p = w_τ`. -/
noncomputable def colourEnergy (M ν : ℝ) (w : Trial) (τ : ℝ) : ℝ :=
  M / 2 * (1 / (2 * Real.pi) * ∫ θ in (0:ℝ)..(2 * Real.pi), (w.dt τ θ ^ 2 + ν ^ 2 * w.dx τ θ ^ 2))

/-- `C.VAR`, C346: signed reading `J = −M ∫ p w_θ dμ` (generator of `w(θ) ↦ w(θ − δ)`). -/
noncomputable def colourJ (M : ℝ) (w : Trial) (τ : ℝ) : ℝ :=
  -M * (1 / (2 * Real.pi) * ∫ θ in (0:ℝ)..(2 * Real.pi), w.dt τ θ * w.dx τ θ)

/-- `C.VAR`, C348-350: on a smooth twisted solution of `M (w_ττ − ν² w_θθ) = f`,
`Ė = ∫ f p dμ`. -/
theorem colour_energy_power (M ν : ℝ) (f : ℝ → ℝ → ℝ) (w : Field)
    (hw : ∀ τ θ, w.val τ (θ + 2 * Real.pi) = -w.val τ θ)
    (heq : ∀ τ θ, M * (w.dtt τ θ - ν ^ 2 * w.dxx τ θ) = f τ θ) (τ : ℝ) :
    HasDerivAt (colourEnergy M ν w.toTrial)
      (1 / (2 * Real.pi) * ∫ θ in (0:ℝ)..(2 * Real.pi), f τ θ * w.dt τ θ) τ := by
  have hF : Continuous (Function.uncurry fun τ θ => w.dt τ θ ^ 2 + ν ^ 2 * w.dx τ θ ^ 2) := by
    show Continuous (fun z : ℝ × ℝ => w.dt z.1 z.2 ^ 2 + ν ^ 2 * w.dx z.1 z.2 ^ 2)
    exact (w.cont_dt.pow 2).add (continuous_const.mul (w.cont_dx.pow 2))
  have hF' : Continuous (Function.uncurry fun τ θ =>
      2 * w.dt τ θ * w.dtt τ θ + ν ^ 2 * (2 * w.dx τ θ * w.dtx τ θ)) := by
    show Continuous (fun z : ℝ × ℝ =>
      2 * w.dt z.1 z.2 * w.dtt z.1 z.2 + ν ^ 2 * (2 * w.dx z.1 z.2 * w.dtx z.1 z.2))
    exact ((continuous_const.mul w.cont_dt).mul w.cont_dtt).add
      (continuous_const.mul ((continuous_const.mul w.cont_dx).mul w.cont_dtx))
  have hd : ∀ τ θ, HasDerivAt (fun t => w.dt t θ ^ 2 + ν ^ 2 * w.dx t θ ^ 2)
      (2 * w.dt τ θ * w.dtt τ θ + ν ^ 2 * (2 * w.dx τ θ * w.dtx τ θ)) τ := by
    intro τ θ
    have := ((w.has_dtt τ θ).pow 2).add (((w.has_dxt τ θ).pow 2).const_mul (ν ^ 2))
    convert this using 1; push_cast; ring
  have hdi := hasDerivAt_integral_of_continuous (a := 0) (b := 2 * Real.pi) hF hF' hd τ
  -- integrate by parts the gradient term; the twisted boundary product is periodic
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * Real.pi)
    (u := fun x => w.dx τ x) (v := fun x => w.dt τ x) (u' := fun x => w.dxx τ x)
    (v' := fun x => w.dtx τ x) (fun x _ => w.has_dxx τ x) (fun x _ => w.has_dtx τ x)
    ((cont_slice_right w.cont_dxx τ).intervalIntegrable _ _)
    ((cont_slice_right w.cont_dtx τ).intervalIntegrable _ _)
  have b1 := dx_twisted w.toTrial (2 * Real.pi) hw τ 0
  have b2 := dt_twisted w.toTrial (2 * Real.pi) hw τ 0
  simp only [zero_add] at b1 b2
  rw [b1, b2] at ibp
  -- the pointwise identity `M · (integrand) = 2 f p + 2 M ν² (w_θθ p + w_θ w_θτ)`
  have e : (fun θ => M * (2 * w.dt τ θ * w.dtt τ θ + ν ^ 2 * (2 * w.dx τ θ * w.dtx τ θ))) =
      fun θ => 2 * (f τ θ * w.dt τ θ) +
        2 * M * ν ^ 2 * (w.dxx τ θ * w.dt τ θ + w.dx τ θ * w.dtx τ θ) := by
    funext θ; rw [← heq τ θ]; ring
  have hfc : Continuous (fun θ => f τ θ) := by
    have e2 : (fun θ => f τ θ) = fun θ => M * (w.dtt τ θ - ν ^ 2 * w.dxx τ θ) :=
      funext fun θ => (heq τ θ).symm
    rw [e2]
    exact continuous_const.mul ((cont_slice_right w.cont_dtt τ).sub
      (continuous_const.mul (cont_slice_right w.cont_dxx τ)))
  have hval : M * ∫ θ in (0:ℝ)..(2 * Real.pi),
      (2 * w.dt τ θ * w.dtt τ θ + ν ^ 2 * (2 * w.dx τ θ * w.dtx τ θ)) =
      2 * ∫ θ in (0:ℝ)..(2 * Real.pi), f τ θ * w.dt τ θ := by
    rw [← intervalIntegral.integral_const_mul, e,
      intervalIntegral.integral_add (f := fun θ => 2 * (f τ θ * w.dt τ θ))
        (g := fun θ => 2 * M * ν ^ 2 * (w.dxx τ θ * w.dt τ θ + w.dx τ θ * w.dtx τ θ))
        ((hfc.mul (cont_slice_right w.cont_dt τ)).const_mul 2 |>.intervalIntegrable _ _)
        (((cont_slice_right (cont_mul2 w.cont_dxx w.cont_dt) τ).add
          (cont_slice_right (cont_mul2 w.cont_dx w.cont_dtx) τ)).const_mul _
          |>.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (f := fun θ => w.dxx τ θ * w.dt τ θ)
        (g := fun θ => w.dx τ θ * w.dtx τ θ)
        ((cont_slice_right (cont_mul2 w.cont_dxx w.cont_dt) τ).intervalIntegrable _ _)
        ((cont_slice_right (cont_mul2 w.cont_dx w.cont_dtx) τ).intervalIntegrable _ _), ibp]
    ring
  unfold colourEnergy
  have h2 := (hdi.const_mul (1 / (2 * Real.pi))).const_mul (M / 2)
  convert h2 using 1
  have : M / 2 * (1 / (2 * Real.pi) * ∫ θ in (0:ℝ)..(2 * Real.pi),
      (2 * w.dt τ θ * w.dtt τ θ + ν ^ 2 * (2 * w.dx τ θ * w.dtx τ θ))) =
      1 / (2 * Real.pi) * ((M * ∫ θ in (0:ℝ)..(2 * Real.pi),
      (2 * w.dt τ θ * w.dtt τ θ + ν ^ 2 * (2 * w.dx τ θ * w.dtx τ θ))) / 2) := by ring
  rw [this, hval]; ring

/-- `C.VAR`, C348-350: on a smooth twisted solution of `M (w_ττ − ν² w_θθ) = f`,
`J̇ = −∫ f w_θ dμ`. -/
theorem colour_J_power (M ν : ℝ) (f : ℝ → ℝ → ℝ) (w : Field)
    (hw : ∀ τ θ, w.val τ (θ + 2 * Real.pi) = -w.val τ θ)
    (heq : ∀ τ θ, M * (w.dtt τ θ - ν ^ 2 * w.dxx τ θ) = f τ θ) (τ : ℝ) :
    HasDerivAt (colourJ M w.toTrial)
      (-(1 / (2 * Real.pi) * ∫ θ in (0:ℝ)..(2 * Real.pi), f τ θ * w.dx τ θ)) τ := by
  have hF : Continuous (Function.uncurry fun τ θ => w.dt τ θ * w.dx τ θ) :=
    cont_mul2 w.cont_dt w.cont_dx
  have hF' : Continuous (Function.uncurry fun τ θ =>
      w.dtt τ θ * w.dx τ θ + w.dt τ θ * w.dtx τ θ) := by
    show Continuous (fun z : ℝ × ℝ => w.dtt z.1 z.2 * w.dx z.1 z.2 + w.dt z.1 z.2 * w.dtx z.1 z.2)
    exact (w.cont_dtt.mul w.cont_dx).add (w.cont_dt.mul w.cont_dtx)
  have hd : ∀ τ θ, HasDerivAt (fun t => w.dt t θ * w.dx t θ)
      (w.dtt τ θ * w.dx τ θ + w.dt τ θ * w.dtx τ θ) τ :=
    fun τ θ => (w.has_dtt τ θ).mul (w.has_dxt τ θ)
  have hdi := hasDerivAt_integral_of_continuous (a := 0) (b := 2 * Real.pi) hF hF' hd τ
  -- ∫ p p_θ = [p²/2] = 0 and ∫ w_θθ w_θ = [w_θ²/2] = 0 on the twisted loop
  have i1 := integral_mul_self_deriv (a := 0) (b := 2 * Real.pi) (g := fun x => w.dt τ x)
    (g' := fun x => w.dtx τ x) (fun x => w.has_dtx τ x) (cont_slice_right w.cont_dtx τ)
  have i2 := integral_mul_self_deriv (a := 0) (b := 2 * Real.pi) (g := fun x => w.dx τ x)
    (g' := fun x => w.dxx τ x) (fun x => w.has_dxx τ x) (cont_slice_right w.cont_dxx τ)
  have b1 := dx_twisted w.toTrial (2 * Real.pi) hw τ 0
  have b2 := dt_twisted w.toTrial (2 * Real.pi) hw τ 0
  simp only [zero_add] at b1 b2
  simp only [b1, b2, neg_sq, sub_self, zero_div] at i1 i2
  have key : M * ∫ θ in (0:ℝ)..(2 * Real.pi), (w.dtt τ θ * w.dx τ θ + w.dt τ θ * w.dtx τ θ) =
      ∫ θ in (0:ℝ)..(2 * Real.pi), f τ θ * w.dx τ θ := by
    have e : (fun θ => M * (w.dtt τ θ * w.dx τ θ + w.dt τ θ * w.dtx τ θ)) =
        fun θ => f τ θ * w.dx τ θ + (M * ν ^ 2 * (w.dx τ θ * w.dxx τ θ) +
          M * (w.dt τ θ * w.dtx τ θ)) := by
      funext θ; rw [← heq τ θ]; ring
    rw [← intervalIntegral.integral_const_mul, e, intervalIntegral.integral_add,
      intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, i1, i2]
    · ring
    · exact ((cont_slice_right (cont_mul2 w.cont_dx w.cont_dxx) τ).intervalIntegrable _ _
        ).const_mul _
    · exact ((cont_slice_right (cont_mul2 w.cont_dt w.cont_dtx) τ).intervalIntegrable _ _
        ).const_mul _
    · have hfc : Continuous (fun θ => f τ θ) := by
        have e2 : (fun θ => f τ θ) = fun θ => M * (w.dtt τ θ - ν ^ 2 * w.dxx τ θ) :=
          funext fun θ => (heq τ θ).symm
        rw [e2]
        exact continuous_const.mul ((cont_slice_right w.cont_dtt τ).sub
          (continuous_const.mul (cont_slice_right w.cont_dxx τ)))
      exact (hfc.mul (cont_slice_right w.cont_dx τ)).intervalIntegrable _ _
    · exact (((cont_slice_right (cont_mul2 w.cont_dx w.cont_dxx) τ).const_mul _).add
        ((cont_slice_right (cont_mul2 w.cont_dt w.cont_dtx) τ).const_mul _)).intervalIntegrable _ _
  unfold colourJ
  have := (hdi.const_mul (1 / (2 * Real.pi))).const_mul (-M)
  convert this using 1
  rw [← key]; ring

/-! ## F · the fixed-end flavour interval (F414-421) -/

/-- `F.WAVE`, F416: `S = (𝓘/2) ∫ (⟨u_τ, u_τ⟩ − v² ⟨u_ξ, u_ξ⟩) dτ` with `⟨a, b⟩ = ∫₀ᴸ a b dξ/L`. -/
noncomputable def flavourAction (I v T L : ℝ) (u : Trial) : ℝ :=
  action (I / L) (fun _ => v ^ 2) T 0 L u

/-- `F.WAVE`, F419-421: with fixed ends the spatial term and both time-end variations vanish and
the first variation is `−(𝓘/L) ∫∫ (u_ττ − v² u_ξξ) δu dξ dτ`. -/
theorem flavour_variation (I v T L : ℝ) (u : Field) (δ : Trial)
    (hT0 : ∀ ξ, δ.val 0 ξ = 0) (hTT : ∀ ξ, δ.val T ξ = 0)
    (e0 : ∀ τ, δ.val τ 0 = 0) (eL : ∀ τ, δ.val τ L = 0) :
    HasDerivAt (fun ε => flavourAction I v T L (u.toTrial.addSmul δ ε))
      (-(I / L) * ∫ τ in (0:ℝ)..T, ∫ ξ in (0:ℝ)..L,
        (u.dtt τ ξ - v ^ 2 * u.dxx τ ξ) * δ.val τ ξ) 0 :=
  firstVariation (I / L) (c₂ := fun _ => v ^ 2) continuous_const T 0 L u δ hT0 hTT
    (fun τ => by rw [e0 τ, eL τ]; ring)

/-- `F.WAVE`, F421: stationarity gives `u_ττ = v² u_ξξ` in the interior. -/
theorem flavour_euler (I v T L : ℝ) (hI : I ≠ 0) (hL : L ≠ 0) (u : Field)
    (hstat : ∀ δ : Trial, (∀ ξ, δ.val 0 ξ = 0) → (∀ ξ, δ.val T ξ = 0) →
      (∀ τ, δ.val τ 0 = 0) → (∀ τ, δ.val τ L = 0) →
      HasDerivAt (fun ε => flavourAction I v T L (u.toTrial.addSmul δ ε)) 0 0) :
    ∀ τ ∈ Ioo 0 T, ∀ ξ ∈ Ioo 0 L, u.dtt τ ξ = v ^ 2 * u.dxx τ ξ :=
  euler_fixed (I / L) (div_ne_zero hI hL) continuous_const T 0 L u hstat

/-! ## I, G, E · periodic loops (I294-309, G351-367, E274-280) -/

/-- `I.WAVE`, I296: `S_* = (κ/2) ∫dτ ∫ (u_τ² − ν_I² u_θ²) dμ`, `dμ = dθ/(2π)`. -/
noncomputable def inertiaAction (κ ν T : ℝ) (u : Trial) : ℝ :=
  action (κ / (2 * Real.pi)) (fun _ => ν ^ 2) T 0 (2 * Real.pi) u

/-- `I.WAVE`, I299-304: a variation vanishing at the two clock endpoints of a periodic field
gives `δS_* = −κ ∫dτ ∫ (u_ττ − ν_I² u_θθ) δu dμ`; the seam terms cancel by periodicity. -/
theorem inertia_variation (κ ν T : ℝ) (u : Field) (δ : Trial)
    (hu : ∀ τ θ, u.val τ (θ + 2 * Real.pi) = u.val τ θ)
    (hδ : ∀ τ θ, δ.val τ (θ + 2 * Real.pi) = δ.val τ θ)
    (hT0 : ∀ θ, δ.val 0 θ = 0) (hTT : ∀ θ, δ.val T θ = 0) :
    HasDerivAt (fun ε => inertiaAction κ ν T (u.toTrial.addSmul δ ε))
      (-(κ / (2 * Real.pi)) * ∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi),
        (u.dtt τ θ - ν ^ 2 * u.dxx τ θ) * δ.val τ θ) 0 :=
  firstVariation (κ / (2 * Real.pi)) (c₂ := fun _ => ν ^ 2) continuous_const T 0 (2 * Real.pi)
    u δ hT0 hTT (boundary_periodic u δ (2 * Real.pi) hu hδ)

/-- `I.WAVE`, I304: stationarity gives `u_ττ = ν_I² u_θθ` in the interior. -/
theorem inertia_euler (κ ν T : ℝ) (hκ : κ ≠ 0) (u : Field)
    (hu : ∀ τ θ, u.val τ (θ + 2 * Real.pi) = u.val τ θ)
    (hstat : ∀ δ : Trial, (∀ τ θ, δ.val τ (θ + 2 * Real.pi) = δ.val τ θ) →
      (∀ θ, δ.val 0 θ = 0) → (∀ θ, δ.val T θ = 0) →
      HasDerivAt (fun ε => inertiaAction κ ν T (u.toTrial.addSmul δ ε)) 0 0) :
    ∀ τ ∈ Ioo 0 T, ∀ θ ∈ Ioo 0 (2 * Real.pi), u.dtt τ θ = ν ^ 2 * u.dxx τ θ :=
  euler_periodic (κ / (2 * Real.pi)) (div_ne_zero hκ (by positivity)) continuous_const T u hu hstat

/-- `G.WORK`, G353: the held receiver `S = (κ/2) ∫ds dμ (u_s² − ν² F u_θ²)`, with
`F = 1 + λ h` allowed to vary with receiver time `s` (GP2, GP3). -/
noncomputable def receiverAction (κ ν T : ℝ) (F : ℝ → ℝ) (u : Trial) : ℝ :=
  action (κ / (2 * Real.pi)) (fun s => ν ^ 2 * F s) T 0 (2 * Real.pi) u

/-- `G.WORK`, G356-360: `δS = −κ ∫ds dμ (u_ss − ν² F u_θθ) δu`; periodicity cancels the spatial
boundary term. -/
theorem receiver_variation (κ ν T : ℝ) {F : ℝ → ℝ} (hF : Continuous F) (u : Field) (δ : Trial)
    (hu : ∀ τ θ, u.val τ (θ + 2 * Real.pi) = u.val τ θ)
    (hδ : ∀ τ θ, δ.val τ (θ + 2 * Real.pi) = δ.val τ θ)
    (hT0 : ∀ θ, δ.val 0 θ = 0) (hTT : ∀ θ, δ.val T θ = 0) :
    HasDerivAt (fun ε => receiverAction κ ν T F (u.toTrial.addSmul δ ε))
      (-(κ / (2 * Real.pi)) * ∫ τ in (0:ℝ)..T, ∫ θ in (0:ℝ)..(2 * Real.pi),
        (u.dtt τ θ - ν ^ 2 * F τ * u.dxx τ θ) * δ.val τ θ) 0 :=
  firstVariation (κ / (2 * Real.pi)) (continuous_const.mul hF) T 0 (2 * Real.pi) u δ hT0 hTT
    (boundary_periodic u δ (2 * Real.pi) hu hδ)

/-- `G.WORK`, G358: stationarity gives the receiver wave equation `u_ss = ν² F u_θθ`. -/
theorem receiver_euler (κ ν T : ℝ) (hκ : κ ≠ 0) {F : ℝ → ℝ} (hF : Continuous F) (u : Field)
    (hu : ∀ τ θ, u.val τ (θ + 2 * Real.pi) = u.val τ θ)
    (hstat : ∀ δ : Trial, (∀ τ θ, δ.val τ (θ + 2 * Real.pi) = δ.val τ θ) →
      (∀ θ, δ.val 0 θ = 0) → (∀ θ, δ.val T θ = 0) →
      HasDerivAt (fun ε => receiverAction κ ν T F (u.toTrial.addSmul δ ε)) 0 0) :
    ∀ τ ∈ Ioo 0 T, ∀ θ ∈ Ioo 0 (2 * Real.pi), u.dtt τ θ = ν ^ 2 * F τ * u.dxx τ θ :=
  euler_periodic (κ / (2 * Real.pi)) (div_ne_zero hκ (by positivity)) (continuous_const.mul hF)
    T u hu hstat

/-- `E.VAR`, E276: the charge-coupling receiver `S_E = (κ_E/2) ∫dt dμ [w_t² − (c_E/R_E)² w_θ²]`. -/
noncomputable def ecReceiverAction (κE cE RE T : ℝ) (w : Trial) : ℝ :=
  action (κE / (2 * Real.pi)) (fun _ => (cE / RE) ^ 2) T 0 (2 * Real.pi) w

/-- `E.VAR`, E276-280: with fixed temporal endpoints the spatial boundary term cancels by
periodicity, and stationarity gives `w_tt = (c_E/R_E)² w_θθ`. -/
theorem ec_receiver_euler (κE cE RE T : ℝ) (hκ : κE ≠ 0) (w : Field)
    (hw : ∀ τ θ, w.val τ (θ + 2 * Real.pi) = w.val τ θ)
    (hstat : ∀ δ : Trial, (∀ τ θ, δ.val τ (θ + 2 * Real.pi) = δ.val τ θ) →
      (∀ θ, δ.val 0 θ = 0) → (∀ θ, δ.val T θ = 0) →
      HasDerivAt (fun ε => ecReceiverAction κE cE RE T (w.toTrial.addSmul δ ε)) 0 0) :
    ∀ τ ∈ Ioo 0 T, ∀ θ ∈ Ioo 0 (2 * Real.pi), w.dtt τ θ = (cE / RE) ^ 2 * w.dxx τ θ :=
  euler_periodic (κE / (2 * Real.pi)) (div_ne_zero hκ (by positivity)) continuous_const T w hw
    hstat

/-! ## Energy and power on smooth solutions of the loop and interval equations -/

/-- `c₁/2 ∫₀ᴾ (u_τ² + c₂(τ) u_θ²) dθ`. -/
noncomputable def waveEnergy (c₁ : ℝ) (c₂ : ℝ → ℝ) (P : ℝ) (u : Trial) (τ : ℝ) : ℝ :=
  c₁ / 2 * ∫ θ in (0:ℝ)..P, (u.dt τ θ ^ 2 + c₂ τ * u.dx τ θ ^ 2)

/-- On a smooth solution of `u_ττ = c₂(τ) u_θθ` whose boundary product `u_τ u_θ` takes equal
values at `0` and `P`, `d/dτ (c₁/2 ∫ (u_τ² + c₂ u_θ²)) = (c₁/2) c₂′ ∫ u_θ²`: the wave-equation
terms cancel under the integral. -/
theorem waveEnergy_hasDerivAt (c₁ : ℝ) {c₂ c₂' : ℝ → ℝ} (hc₂ : ∀ τ, HasDerivAt c₂ (c₂' τ) τ)
    (hc₂c : Continuous c₂) (hc₂' : Continuous c₂') (P : ℝ) (u : Field)
    (hwave : ∀ τ θ, u.dtt τ θ = c₂ τ * u.dxx τ θ)
    (hbd : ∀ τ, u.dt τ P * u.dx τ P = u.dt τ 0 * u.dx τ 0) (τ : ℝ) :
    HasDerivAt (waveEnergy c₁ c₂ P u.toTrial)
      (c₁ / 2 * (c₂' τ * ∫ θ in (0:ℝ)..P, u.dx τ θ ^ 2)) τ := by
  have hF : Continuous (Function.uncurry fun τ θ => u.dt τ θ ^ 2 + c₂ τ * u.dx τ θ ^ 2) := by
    show Continuous (fun z : ℝ × ℝ => u.dt z.1 z.2 ^ 2 + c₂ z.1 * u.dx z.1 z.2 ^ 2)
    exact (u.cont_dt.pow 2).add ((hc₂c.comp continuous_fst).mul (u.cont_dx.pow 2))
  have hF' : Continuous (Function.uncurry fun τ θ =>
      2 * u.dt τ θ * u.dtt τ θ + (c₂' τ * u.dx τ θ ^ 2 + c₂ τ * (2 * u.dx τ θ * u.dtx τ θ))) := by
    show Continuous (fun z : ℝ × ℝ => 2 * u.dt z.1 z.2 * u.dtt z.1 z.2 +
      (c₂' z.1 * u.dx z.1 z.2 ^ 2 + c₂ z.1 * (2 * u.dx z.1 z.2 * u.dtx z.1 z.2)))
    exact ((continuous_const.mul u.cont_dt).mul u.cont_dtt).add
      (((hc₂'.comp continuous_fst).mul (u.cont_dx.pow 2)).add
        ((hc₂c.comp continuous_fst).mul ((continuous_const.mul u.cont_dx).mul u.cont_dtx)))
  have hd : ∀ τ θ, HasDerivAt (fun t => u.dt t θ ^ 2 + c₂ t * u.dx t θ ^ 2)
      (2 * u.dt τ θ * u.dtt τ θ + (c₂' τ * u.dx τ θ ^ 2 + c₂ τ * (2 * u.dx τ θ * u.dtx τ θ))) τ := by
    intro τ θ
    have := ((u.has_dtt τ θ).pow 2).add ((hc₂ τ).mul ((u.has_dxt τ θ).pow 2))
    convert this using 1; simp only [Pi.pow_apply]; push_cast; ring
  have hdi := hasDerivAt_integral_of_continuous (a := 0) (b := P) hF hF' hd τ
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := P)
    (u := fun x => u.dt τ x) (v := fun x => u.dx τ x) (u' := fun x => u.dtx τ x)
    (v' := fun x => u.dxx τ x) (fun x _ => u.has_dtx τ x) (fun x _ => u.has_dxx τ x)
    ((cont_slice_right u.cont_dtx τ).intervalIntegrable _ _)
    ((cont_slice_right u.cont_dxx τ).intervalIntegrable _ _)
  rw [hbd τ, sub_self, zero_sub] at ibp
  have hval : ∫ θ in (0:ℝ)..P,
      (2 * u.dt τ θ * u.dtt τ θ + (c₂' τ * u.dx τ θ ^ 2 + c₂ τ * (2 * u.dx τ θ * u.dtx τ θ))) =
      c₂' τ * ∫ θ in (0:ℝ)..P, u.dx τ θ ^ 2 := by
    have e : (fun θ => 2 * u.dt τ θ * u.dtt τ θ +
        (c₂' τ * u.dx τ θ ^ 2 + c₂ τ * (2 * u.dx τ θ * u.dtx τ θ))) =
        fun θ => 2 * c₂ τ * (u.dt τ θ * u.dxx τ θ + u.dtx τ θ * u.dx τ θ) +
          c₂' τ * u.dx τ θ ^ 2 := by
      funext θ; rw [hwave]; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add, ibp]
    · ring
    · exact (cont_slice_right (cont_mul2 u.cont_dt u.cont_dxx) τ).intervalIntegrable _ _
    · exact (cont_slice_right (cont_mul2 u.cont_dtx u.cont_dx) τ).intervalIntegrable _ _
    · exact (((cont_slice_right (cont_mul2 u.cont_dt u.cont_dxx) τ).add
        (cont_slice_right (cont_mul2 u.cont_dtx u.cont_dx) τ)).intervalIntegrable _ _).const_mul _
    · exact ((cont_slice_right u.cont_dx τ).pow 2 |>.intervalIntegrable _ _).const_mul _
  rw [hval] at hdi
  unfold waveEnergy
  exact hdi.const_mul (c₁ / 2)

/-- `I.WAVE`, I306-307: the inertia energy `E_* = (κ/2) ∫ (u_τ² + ν_I² u_θ²) dμ` is constant on a
smooth periodic solution. -/
theorem inertia_energy_const (κ ν : ℝ) (u : Field)
    (hu : ∀ τ θ, u.val τ (θ + 2 * Real.pi) = u.val τ θ)
    (hwave : ∀ τ θ, u.dtt τ θ = ν ^ 2 * u.dxx τ θ) (τ : ℝ) :
    HasDerivAt (waveEnergy (κ / (2 * Real.pi)) (fun _ => ν ^ 2) (2 * Real.pi) u.toTrial) 0 τ := by
  have h := waveEnergy_hasDerivAt (κ / (2 * Real.pi)) (c₂ := fun _ => ν ^ 2) (c₂' := fun _ => 0)
    (fun τ => hasDerivAt_const τ _) continuous_const continuous_const (2 * Real.pi) u hwave
    (fun τ => by
      have h1 := dt_periodic u.toTrial (2 * Real.pi) hu τ 0
      have h2 := dx_periodic u.toTrial (2 * Real.pi) hu τ 0
      simp only [zero_add] at h1 h2
      rw [h1, h2]) τ
  simpa using h

/-- `G.WORK`, G363-367: the receiver energy `E_G = ∫ π²/(2κ) dμ + (κν²/2) F D`,
`π = κ u_s`, `D = ∫ u_θ² dμ`, written over `[0, 2π]` with `dμ = dθ/(2π)`. -/
noncomputable def receiverEnergy (κ ν : ℝ) (F : ℝ → ℝ) (u : Trial) (s : ℝ) : ℝ :=
  1 / (2 * Real.pi) * (∫ θ in (0:ℝ)..(2 * Real.pi), (κ * u.dt s θ) ^ 2 / (2 * κ)) +
    κ * ν ^ 2 / 2 * F s * (1 / (2 * Real.pi) * ∫ θ in (0:ℝ)..(2 * Real.pi), u.dx s θ ^ 2)

/-- `G.WORK`, G367: along a smooth periodic solution of `u_ss = ν² F u_θθ` with differentiable
`F`, `dE_G/ds = (κν²/2) F′ D`. -/
theorem receiver_energy_power (κ ν : ℝ) (hκ : κ ≠ 0) {F F' : ℝ → ℝ}
    (hFd : ∀ s, HasDerivAt F (F' s) s) (hFc : Continuous F) (hF'c : Continuous F') (u : Field)
    (hu : ∀ τ θ, u.val τ (θ + 2 * Real.pi) = u.val τ θ)
    (hwave : ∀ τ θ, u.dtt τ θ = ν ^ 2 * F τ * u.dxx τ θ) (s : ℝ) :
    HasDerivAt (receiverEnergy κ ν F u.toTrial)
      (κ * ν ^ 2 / 2 * F' s * (1 / (2 * Real.pi) * ∫ θ in (0:ℝ)..(2 * Real.pi), u.dx s θ ^ 2)) s := by
  have heq : receiverEnergy κ ν F u.toTrial =
      waveEnergy (κ / (2 * Real.pi)) (fun s => ν ^ 2 * F s) (2 * Real.pi) u.toTrial := by
    funext s
    unfold receiverEnergy waveEnergy
    have e1 : ∫ θ in (0:ℝ)..(2 * Real.pi), (κ * u.dt s θ) ^ 2 / (2 * κ) =
        κ / 2 * ∫ θ in (0:ℝ)..(2 * Real.pi), u.dt s θ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; field_simp
    have e2 : ∫ θ in (0:ℝ)..(2 * Real.pi), (u.dt s θ ^ 2 + (fun s => ν ^ 2 * F s) s * u.dx s θ ^ 2)
        = (∫ θ in (0:ℝ)..(2 * Real.pi), u.dt s θ ^ 2) +
          ν ^ 2 * F s * ∫ θ in (0:ℝ)..(2 * Real.pi), u.dx s θ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_add (f := fun θ => u.dt s θ ^ 2)
        (g := fun θ => ν ^ 2 * F s * u.dx s θ ^ 2)
        ((cont_slice_right u.cont_dt s).pow 2 |>.intervalIntegrable _ _)
        (((cont_slice_right u.cont_dx s).pow 2).const_mul _ |>.intervalIntegrable _ _)
    rw [e1, e2]
    ring
  rw [heq]
  have h := waveEnergy_hasDerivAt (κ / (2 * Real.pi)) (c₂ := fun s => ν ^ 2 * F s)
    (c₂' := fun s => ν ^ 2 * F' s) (fun s => (hFd s).const_mul (ν ^ 2))
    (continuous_const.mul hFc) (continuous_const.mul hF'c) (2 * Real.pi) u
    (fun τ θ => by rw [hwave]) (fun τ => by
      have h1 := dt_periodic u.toTrial (2 * Real.pi) hu τ 0
      have h2 := dx_periodic u.toTrial (2 * Real.pi) hu τ 0
      simp only [zero_add] at h1 h2
      rw [h1, h2]) s
  convert h using 1
  ring

/-- `F.WAVE`, F437: on a smooth solution of `u_ττ = v² u_ξξ` with fixed ends the flavour energy
`(𝓘/2) ∫ (u_τ² + v² u_ξ²) dξ/L` is constant. -/
theorem flavour_energy_const (I v L : ℝ) (u : Field) (hwave : ∀ τ ξ, u.dtt τ ξ = v ^ 2 * u.dxx τ ξ)
    (h0 : ∀ τ, u.val τ 0 = 0) (hL : ∀ τ, u.val τ L = 0) (τ : ℝ) :
    HasDerivAt (waveEnergy (I / L) (fun _ => v ^ 2) L u.toTrial) 0 τ := by
  have h := waveEnergy_hasDerivAt (I / L) (c₂ := fun _ => v ^ 2) (c₂' := fun _ => 0)
    (fun τ => hasDerivAt_const τ _) continuous_const continuous_const L u hwave
    (fun τ => by rw [dt_fixed u.toTrial 0 h0 τ, dt_fixed u.toTrial L hL τ]; ring) τ
  simpa using h

/-- `I.WAVE`, I309: the two zero means persist on a smooth periodic solution. -/
theorem inertia_means_persist (ν : ℝ) (u : Field)
    (hu : ∀ τ θ, u.val τ (θ + 2 * Real.pi) = u.val τ θ)
    (hwave : ∀ τ θ, u.dtt τ θ = ν ^ 2 * u.dxx τ θ) (τ₀ : ℝ)
    (h0 : ∫ θ in (0:ℝ)..(2 * Real.pi), u.val τ₀ θ = 0)
    (h1 : ∫ θ in (0:ℝ)..(2 * Real.pi), u.dt τ₀ θ = 0) (τ : ℝ) :
    (∫ θ in (0:ℝ)..(2 * Real.pi), u.val τ θ) = 0 ∧ ∫ θ in (0:ℝ)..(2 * Real.pi), u.dt τ θ = 0 := by
  have d1 : ∀ t, HasDerivAt (fun t => ∫ θ in (0:ℝ)..(2 * Real.pi), u.dt t θ) 0 t := by
    intro t
    have h := hasDerivAt_integral_of_continuous (a := 0) (b := 2 * Real.pi) u.cont_dt u.cont_dtt
      u.has_dtt t
    have hz : ∫ θ in (0:ℝ)..(2 * Real.pi), u.dtt t θ = 0 := by
      have e : (fun θ => u.dtt t θ) = fun θ => ν ^ 2 * u.dxx t θ := funext fun θ => hwave t θ
      rw [e, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => u.has_dxx t x)
          ((cont_slice_right u.cont_dxx t).intervalIntegrable _ _)]
      have hp := dx_periodic u.toTrial (2 * Real.pi) hu t 0
      simp only [zero_add] at hp
      rw [hp]; ring
    rwa [hz] at h
  have c1 : ∀ t, (∫ θ in (0:ℝ)..(2 * Real.pi), u.dt t θ) = 0 := by
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (d1 t).differentiableAt) (fun t => (d1 t).deriv)
      t τ₀
    rw [this, h1]
  have d0 : ∀ t, HasDerivAt (fun t => ∫ θ in (0:ℝ)..(2 * Real.pi), u.val t θ) 0 t := by
    intro t
    have h := hasDerivAt_integral_of_continuous (a := 0) (b := 2 * Real.pi) u.cont_val u.cont_dt
      u.has_dt t
    rwa [c1 t] at h
  refine ⟨?_, c1 τ⟩
  have := is_const_of_deriv_eq_zero (fun t => (d0 t).differentiableAt) (fun t => (d0 t).deriv)
    τ τ₀
  rw [this, h0]

/-- A continuous function, nonnegative on `[0, P]`, with zero integral over `[0, P]`, vanishes on
`[0, P]`. -/
lemma eq_zero_of_integral_eq_zero {G : ℝ → ℝ} (hG : Continuous G) {P : ℝ} (hP : 0 < P)
    (hnn : ∀ x ∈ Icc 0 P, 0 ≤ G x) (hI : ∫ x in (0:ℝ)..P, G x = 0) : ∀ x ∈ Icc 0 P, G x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < G x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  have hev : ∀ᶠ y in 𝓝 x, 0 < G y := (hG.tendsto x).eventually (lt_mem_nhds hpos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set p := max 0 (x - r / 2); set q := min P (x + r / 2)
  have hpq : p < q := by
    simp only [p, q, max_lt_iff, lt_min_iff]
    refine ⟨⟨hP, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have := integral_pos_of_nonneg_of_pos_on hG (a := 0) (b := P) (p := p) (q := q)
    (le_max_left _ _) hpq (min_le_left _ _) hnn (by
      intro y hy
      apply hball
      rw [Real.dist_eq, abs_lt]
      have h1 : x - r / 2 ≤ p := le_max_right _ _
      have h2 : q ≤ x + r / 2 := min_le_right _ _
      constructor <;> linarith [hy.1, hy.2])
  linarith

/-- `I.WAVE`, I309: on mean-zero data on `[0, P]`, zero energy `c₁/2 ∫ (u_τ² + c₂ u_θ²) = 0`
(with `c₁, c₂ > 0`) forces `u_θ = u_τ = 0` and then `u = 0` on `[0, P]`. -/
theorem zero_of_energy_zero {c₁ c₂ P : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hP : 0 < P)
    (u : Trial) (τ : ℝ)
    (hE : c₁ / 2 * ∫ θ in (0:ℝ)..P, (u.dt τ θ ^ 2 + c₂ * u.dx τ θ ^ 2) = 0)
    (hmean : ∫ θ in (0:ℝ)..P, u.val τ θ = 0) :
    ∀ θ ∈ Icc 0 P, u.val τ θ = 0 ∧ u.dt τ θ = 0 ∧ u.dx τ θ = 0 := by
  have hI : ∫ θ in (0:ℝ)..P, (u.dt τ θ ^ 2 + c₂ * u.dx τ θ ^ 2) = 0 := by
    rcases mul_eq_zero.1 hE with h | h
    · linarith
    · exact h
  have hG : Continuous (fun θ => u.dt τ θ ^ 2 + c₂ * u.dx τ θ ^ 2) :=
    ((cont_slice_right u.cont_dt τ).pow 2).add (continuous_const.mul
      ((cont_slice_right u.cont_dx τ).pow 2))
  have hz := eq_zero_of_integral_eq_zero hG hP (fun x _ => by positivity) hI
  have hdt : ∀ θ ∈ Icc 0 P, u.dt τ θ = 0 := fun θ hθ => by
    have := hz θ hθ; nlinarith [sq_nonneg (u.dt τ θ), sq_nonneg (u.dx τ θ)]
  have hdx : ∀ θ ∈ Icc 0 P, u.dx τ θ = 0 := fun θ hθ => by
    have := hz θ hθ
    have h1 : c₂ * u.dx τ θ ^ 2 = 0 := by nlinarith [sq_nonneg (u.dt τ θ), sq_nonneg (u.dx τ θ)]
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  -- the slice is constant on [0, P]
  have hconst : ∀ θ ∈ Icc 0 P, u.val τ θ = u.val τ 0 := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with h | h
    · rw [← h]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => u.val τ x)
      (fun x => u.dx τ x) h ((cont_slice_right u.cont_val τ).continuousOn)
      (fun x _ => u.has_dx τ x)
    rw [hdx c ⟨hc.1.le, by linarith [hc.2, hθ.2]⟩] at hslope
    have : u.val τ θ - u.val τ 0 = 0 := by
      have hne : θ - 0 ≠ 0 := by linarith
      field_simp at hslope; linarith
    linarith
  have hv0 : u.val τ 0 = 0 := by
    have e : ∫ θ in (0:ℝ)..P, u.val τ θ = ∫ θ in (0:ℝ)..P, u.val τ 0 := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le hP.le] at hθ
      exact hconst θ hθ
    rw [e, intervalIntegral.integral_const, smul_eq_mul] at hmean
    rcases mul_eq_zero.1 hmean with h | h
    · linarith
    · exact h
  intro θ hθ
  exact ⟨by rw [hconst θ hθ, hv0], hdt θ hθ, hdx θ hθ⟩

end Patterns.Analysis.Variation

/-! ## Axiom audit -/

#print axioms Patterns.Analysis.Variation.hasDerivAt_integral_of_continuous
#print axioms Patterns.Analysis.Variation.action_addSmul
#print axioms Patterns.Analysis.Variation.hasDerivAt_action_addSmul
#print axioms Patterns.Analysis.Variation.actionPair_eq_interior
#print axioms Patterns.Analysis.Variation.firstVariation
#print axioms Patterns.Analysis.Variation.eq_zero_of_pairings
#print axioms Patterns.Analysis.Variation.euler_core
#print axioms Patterns.Analysis.Variation.euler_fixed
#print axioms Patterns.Analysis.Variation.euler_periodic
#print axioms Patterns.Analysis.Variation.twisted_product_periodic
#print axioms Patterns.Analysis.Variation.momentum_density
#print axioms Patterns.Analysis.Variation.electric_variation
#print axioms Patterns.Analysis.Variation.electric_euler
#print axioms Patterns.Analysis.Variation.electricJ_hasDerivAt_zero
#print axioms Patterns.Analysis.Variation.colour_variation
#print axioms Patterns.Analysis.Variation.colour_euler
#print axioms Patterns.Analysis.Variation.colour_energy_power
#print axioms Patterns.Analysis.Variation.colour_J_power
#print axioms Patterns.Analysis.Variation.flavour_variation
#print axioms Patterns.Analysis.Variation.flavour_euler
#print axioms Patterns.Analysis.Variation.flavour_energy_const
#print axioms Patterns.Analysis.Variation.inertia_variation
#print axioms Patterns.Analysis.Variation.inertia_euler
#print axioms Patterns.Analysis.Variation.inertia_energy_const
#print axioms Patterns.Analysis.Variation.inertia_means_persist
#print axioms Patterns.Analysis.Variation.eq_zero_of_integral_eq_zero
#print axioms Patterns.Analysis.Variation.zero_of_energy_zero
#print axioms Patterns.Analysis.Variation.receiver_variation
#print axioms Patterns.Analysis.Variation.receiver_euler
#print axioms Patterns.Analysis.Variation.receiver_energy_power
#print axioms Patterns.Analysis.Variation.ec_receiver_euler
#print axioms Patterns.Analysis.Variation.waveEnergy_hasDerivAt
