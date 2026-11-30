import Pilot.R.Leaves

/-!
# Pilot.R.Centre: the centre coupling in vector and multi-store form (track R, 29 November 2026)

Faithful statements and closures for `G.CENTRE.proper` (G283-285), `S.OWNER.eq8` (S399-406) and
`G.CENTRE.vector` (G304-309). The audit found the first two proved for one scalar velocity, or with additivity
built into the formulation, and the third on one ruler direction. Here the internal velocity lives in any real
normed space (the packet's two internal coordinates included), the whole's terms are any finite family, and the
centre moves in any real inner product space (local orthonormal axes of `ℝ³` included). The shared step, written
once (`msg_810`), is `centre_deriv`: `∂_q[q L₀(y, ẏ/q)] = L₀ − ∂_{ẏ/q}L₀ · (ẏ/q)` at fixed `y, ẏ`.
-/

open Real Set Filter Topology InnerProductSpace

namespace Pilot.R.Cent

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The shared step: `d/dq [q L₀((1/q)ẏ)] = L₀(w) − D(w)` at `w = (1/q)ẏ`, where `D` is the velocity derivative of
`L₀` at `w` (for the dot product over the internal coordinates). -/
lemma centre_deriv (L0 : W → ℝ) (D : W →L[ℝ] ℝ) (ydot : W) {q : ℝ} (hq : q ≠ 0)
    (hL : HasFDerivAt L0 D ((1 / q) • ydot)) :
    HasDerivAt (fun q => q * L0 ((1 / q) • ydot)) (L0 ((1 / q) • ydot) - D ((1 / q) • ydot)) q := by
  have hw : HasDerivAt (fun q : ℝ => (1 / q) • ydot) ((-(1 / q ^ 2)) • ydot) q := by
    have := (hasDerivAt_inv hq).smul_const ydot
    simpa [one_div] using this
  have hc := hL.comp_hasDerivAt q hw
  have := (hasDerivAt_id' q).mul hc
  convert this using 1
  · funext q; rfl
  · simp only [Function.comp_apply, map_smul, smul_eq_mul]
    field_simp
    ring

end Pilot.R.Cent

open Pilot.R.Cent

/-- **Faithful statement of `G.CENTRE.proper`** (G283-285). Source: "For a proper-time action `qL₀(y, ẏ/q)`,
differentiation at fixed `(y, ẏ)` gives `∂_q(qL₀) = L₀ − ∂_{ẏ/q}L₀·(ẏ/q) = −H₀`." For internal coordinates and
velocities in any real normed space (the packet's two coordinates included), every `L₀` with a velocity derivative
`D` at `ẏ/q`, and `q > 0`: the derivative is `L₀ − D(ẏ/q)`, which is `−H₀` with the own energy
`H₀ = D(ẏ/q) − L₀`. Spin G1 (**IMPORT**) and G2 (**UNTRACED**) are the ground of using `q` as the centre clock; the
statement is the derivative itself. Audit (LEAN-3, M): "Lean: one scalar internal velocity w, L0 a function of w
alone. Manuscript: qL0(y, ydot/q) with a dot product over the internal coordinates (the packet has two); no goal
records it." -/
def Pilot.Faithful.G_CENTRE_proper : Prop :=
  ∀ (Y W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (L0 : Y → W → ℝ) (y : Y) (ydot : W) (q : ℝ)
    (D : W →L[ℝ] ℝ), 0 < q → HasFDerivAt (L0 y) D ((1 / q) • ydot) →
    HasDerivAt (fun q => q * L0 y ((1 / q) • ydot)) (L0 y ((1 / q) • ydot) - D ((1 / q) • ydot)) q ∧
    L0 y ((1 / q) • ydot) - D ((1 / q) • ydot) = -(D ((1 / q) • ydot) - L0 y ((1 / q) • ydot))

theorem Pilot.Closed.G_CENTRE_proper : Pilot.Faithful.G_CENTRE_proper := by
  intro Y W _ _ L0 y ydot q D hq hL
  exact ⟨centre_deriv (L0 y) D ydot hq.ne' hL, by ring⟩

/-- **Faithful statement of `S.OWNER.eq8`** (S399-406, S430, S474, S716). Source: "For distinct carried stores
`a`, including the interaction once relative to the same reference, the rest-frame identity is
`Δe_whole = ΔE_sp + Δ(Σ_{other distinct a} E_a + U_int)` (8). To see the ownership, write each separate
proper-time action on the same centre as `L_t = fL₀(y, ẏ/f)`. At fixed `y, ẏ`, differentiation gives
`∂_fL_t = L₀ − (ẏ/f)∂_{ẏ/f}L₀ = −E_own`. Derivatives add for actual distinct terms in the action. A second reading
of the same term does not add a second energy. This is conditional on spin G2 and inertia IP3 where that common
centre coupling is used." The premise is the explicit leaf `H_G2_IP3_centre` (**UNTRACED**): the whole's centre
action is the sum of `fL₀ₐ(yₐ, ẏₐ/f)` over a finite family of distinct terms, each once (an interaction is a term
with no velocity dependence, whose own energy is its `U`). The whole's energy is read as `e_whole = −∂_fL_whole`.
For one configuration: `−∂_fL_whole = Σ_a E_a = E_sp + Σ_{a ≠ sp} E_a`; for two: (8). Audit (LEAN-3, M): "A ring
identity with the whole energy written as the sum of stores; the additivity that (8) asserts from S406 (G2/IP3,
UNTRACED) is built into the formulation (findings A6)." -/
def Pilot.Faithful.S_OWNER_eq8 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (sp : ι) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L0 L0' : ι → W → W → ℝ) (D D' : ι → W →L[ℝ] ℝ) (y ydot y' ydot' : ι → W) (Lw Lw' : ℝ → ℝ)
    (f : ℝ) (ew ew' : ℝ), 0 < f →
    Pilot.Leaf.H_G2_IP3_centre Lw L0 y ydot → Pilot.Leaf.H_G2_IP3_centre Lw' L0' y' ydot' →
    (∀ a, HasFDerivAt (L0 a (y a)) (D a) ((1 / f) • ydot a)) →
    (∀ a, HasFDerivAt (L0' a (y' a)) (D' a) ((1 / f) • ydot' a)) →
    HasDerivAt Lw (-ew) f → HasDerivAt Lw' (-ew') f →
    ew = ∑ a, (D a ((1 / f) • ydot a) - L0 a (y a) ((1 / f) • ydot a)) ∧
    ew = (D sp ((1 / f) • ydot sp) - L0 sp (y sp) ((1 / f) • ydot sp)) +
      ∑ a ∈ Finset.univ.erase sp, (D a ((1 / f) • ydot a) - L0 a (y a) ((1 / f) • ydot a)) ∧
    ew' - ew =
      ((D' sp ((1 / f) • ydot' sp) - L0' sp (y' sp) ((1 / f) • ydot' sp)) -
        (D sp ((1 / f) • ydot sp) - L0 sp (y sp) ((1 / f) • ydot sp))) +
      (∑ a ∈ Finset.univ.erase sp, (D' a ((1 / f) • ydot' a) - L0' a (y' a) ((1 / f) • ydot' a)) -
        ∑ a ∈ Finset.univ.erase sp, (D a ((1 / f) • ydot a) - L0 a (y a) ((1 / f) • ydot a)))

namespace Pilot.R.Cent

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The whole's action on its common centre has `f`-derivative `−Σ_a E_a`. -/
lemma whole_deriv {ι : Type*} [Fintype ι] (L0 : ι → W → W → ℝ) (D : ι → W →L[ℝ] ℝ) (y ydot : ι → W)
    (Lw : ℝ → ℝ) {f : ℝ} (hf : 0 < f) (hc : Pilot.Leaf.H_G2_IP3_centre Lw L0 y ydot)
    (hD : ∀ a, HasFDerivAt (L0 a (y a)) (D a) ((1 / f) • ydot a)) :
    HasDerivAt Lw (-∑ a, (D a ((1 / f) • ydot a) - L0 a (y a) ((1 / f) • ydot a))) f := by
  have hsum : HasDerivAt (fun g => ∑ a, g * L0 a (y a) ((1 / g) • ydot a))
      (∑ a, (L0 a (y a) ((1 / f) • ydot a) - D a ((1 / f) • ydot a))) f :=
    HasDerivAt.fun_sum (fun a _ => centre_deriv (L0 a (y a)) (D a) (ydot a) hf.ne' (hD a))
  have hev : (fun g => ∑ a, g * L0 a (y a) ((1 / g) • ydot a)) =ᶠ[𝓝 f] Lw := by
    filter_upwards [Ioi_mem_nhds hf] with g hg
    exact (hc g hg).symm
  have := hsum.congr_of_eventuallyEq hev.symm
  convert this using 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => by ring)

end Pilot.R.Cent

theorem Pilot.Closed.S_OWNER_eq8 : Pilot.Faithful.S_OWNER_eq8 := by
  intro ι _ _ sp W _ _ L0 L0' D D' y ydot y' ydot' Lw Lw' f ew ew' hf hc hc' hD hD' hw hw'
  have e1 := (whole_deriv L0 D y ydot Lw hf hc hD).unique hw
  have e2 := (whole_deriv L0' D' y' ydot' Lw' hf hc' hD').unique hw'
  have s1 : ew = ∑ a, (D a ((1 / f) • ydot a) - L0 a (y a) ((1 / f) • ydot a)) := by linarith
  have s2 : ew' = ∑ a, (D' a ((1 / f) • ydot' a) - L0' a (y' a) ((1 / f) • ydot' a)) := by linarith
  have split : ∀ (g : ι → ℝ), ∑ a, g a = g sp + ∑ a ∈ Finset.univ.erase sp, g a := by
    intro g; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sp)]
  refine ⟨s1, by rw [s1, split], ?_⟩
  rw [s1, s2, split (fun a => D a ((1 / f) • ydot a) - L0 a (y a) ((1 / f) • ydot a)),
    split (fun a => D' a ((1 / f) • ydot' a) - L0' a (y' a) ((1 / f) • ydot' a))]
  ring

/-! ## G.CENTRE.vector -/

namespace Pilot.R.Cent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The velocity gradient of `W ↦ −E_s √(a − ‖W‖²/c²)` is `(E_s/(c²q)) W` where the root is positive. -/
lemma grad_V (Es c a : ℝ) (hc : 0 < c) (W0 : E) (hpos : 0 < a - ‖W0‖ ^ 2 / c ^ 2) :
    HasGradientAt (fun W : E => -Es * Real.sqrt (a - ‖W‖ ^ 2 / c ^ 2))
      ((Es / (c ^ 2 * Real.sqrt (a - ‖W0‖ ^ 2 / c ^ 2))) • W0) W0 := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hn : HasFDerivAt (fun W : E => ‖W‖ ^ 2) (2 • innerSL ℝ W0) W0 := (hasStrictFDerivAt_norm_sq W0).hasFDerivAt
  have hin : HasFDerivAt (fun W : E => a - ‖W‖ ^ 2 / c ^ 2) (-((1 / c ^ 2) • (2 • innerSL ℝ W0))) W0 := by
    have := (hn.mul_const (1 / c ^ 2)).const_sub a
    convert this using 1
    ext h; simp [div_eq_mul_inv]
  have := (hin.sqrt hpos.ne').const_mul (-Es)
  convert this using 1
  ext h
  simp only [toDual_apply_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    innerSL_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  have hs : 0 < Real.sqrt (a - ‖W0‖ ^ 2 / c ^ 2) := Real.sqrt_pos.2 hpos
  field_simp
  ring

/-- `∇ ln f = f⁻¹ ∇f`. -/
lemma grad_log {f : E → ℝ} {gf : E → E} (hf : ∀ x, HasGradientAt f (gf x) x) (hpos : ∀ x, 0 < f x) (x : E) :
    HasGradientAt (fun x => Real.log (f x)) ((f x)⁻¹ • gf x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have := ((hasGradientAt_iff_hasFDerivAt.1 (hf x)).log (hpos x).ne')
  convert this using 1
  ext h
  simp [toDual_apply_apply, inner_smul_left]

end Pilot.R.Cent

/-- **Faithful statement of `G.CENTRE.vector`** (G304-309, G744, G875). Source: "The centre momentum and force are
`p = E_iV/(c²q)`, `∂_XL_i = −E_iff′/q`. At `V = 0`, `q = f`. The Euler–Lagrange equation gives
`(E_i/(c²f)) d²X/dt² = −E_if′`, `d²X/dt² = −c²ff′`. Since `ds = f dt` at the release point, `d²X/ds² = f⁻²d²X/dt²`
at that instant. In local orthonormal axes, **`a_mono = −c²∇ln f`**, `g_hold = c²∇ln f`,
`F_hold = (E_i/c²)g_hold`. Every positive value of `E_i` cancels." The centre moves in any real inner product space
(local orthonormal axes of `ℝ³` included); `f > 0` has a gradient everywhere; the action is G1's `L = −E_sq`,
`q = √(f(X)² − |V|²/c²)` (`H_G1_action`, **IMPORT**); the history obeys G2's Euler–Lagrange equation
`d/dt∇_VL = ∇_XL` at a release instant `V(t₀) = 0` (`H_G2_EL`, **UNTRACED**). Then the acceleration is
`−c²f∇f`, the monopole acceleration on the held clock is `f⁻²Ẍ = −c²∇ln f`, the hold field is its negative and
the hold force `(E_s/c²)g_hold = E_s∇ln f`, for every `E_s ≠ 0`. No body held at rest is used: the release instant
is a moment of the free history. Audit (LEAN-3, M): "Manuscript: boxed a_mono = -c^2 grad ln f, g_hold and F_hold in
local orthonormal axes. Lean: scalar f and X on one line; no three-dimensional statement and no Targets goal for
it." -/
def Pilot.Faithful.G_CENTRE_vector : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c Es : ℝ) (f : E → ℝ) (gf : E → E) (L : E → E → ℝ) (X V : ℝ → E) (A : E) (t₀ : ℝ),
    0 < c → Es ≠ 0 → (∀ x, 0 < f x) → (∀ x, HasGradientAt f (gf x) x) →
    (∀ t, HasDerivAt X (V t) t) → HasDerivAt V A t₀ → V t₀ = 0 →
    Pilot.Leaf.H_G1_action L Es c f → Pilot.Leaf.H_G2_EL L X V t₀ →
    A = -(c ^ 2 * f (X t₀)) • gf (X t₀) ∧
    ((f (X t₀))⁻¹ ^ 2) • A = -(c ^ 2) • gradient (fun x => Real.log (f x)) (X t₀) ∧
    (Es / c ^ 2) • (-(((f (X t₀))⁻¹ ^ 2) • A)) = Es • gradient (fun x => Real.log (f x)) (X t₀)

theorem Pilot.Closed.G_CENTRE_vector : Pilot.Faithful.G_CENTRE_vector := by
  intro E _ _ _ c Es f gf L X V A t₀ hc hE hfpos hf hX hV hrel hL hEL
  have hc2 : 0 < c ^ 2 := by positivity
  -- the force at the release instant: `∇_X L(·, 0) = −E_s ∇f`
  have hL0 : (fun Y => L Y (V t₀)) = fun Y => -Es * f Y := by
    funext Y
    rw [hL Y (V t₀), hrel, norm_zero]
    simp [Real.sqrt_sq (hfpos Y).le]
  have hgX : gradient (fun Y => L Y (V t₀)) (X t₀) = -Es • gf (X t₀) := by
    rw [hL0]
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have := (hasGradientAt_iff_hasFDerivAt.1 (hf (X t₀))).const_mul (-Es)
    convert this using 1
    ext h; simp [toDual_apply_apply, inner_smul_left]
  -- along the history near `t₀`, the velocity gradient is `s(t) V(t)`
  set q : ℝ → ℝ := fun t => Real.sqrt (f (X t) ^ 2 - ‖V t‖ ^ 2 / c ^ 2) with hq_def
  have hfX : HasDerivAt (fun t => f (X t)) (inner ℝ (gf (X t₀)) (V t₀)) t₀ := by
    have := (hasGradientAt_iff_hasFDerivAt.1 (hf (X t₀))).comp_hasDerivAt t₀ (hX t₀)
    rw [toDual_apply_apply] at this
    exact this
  have hinner : HasDerivAt (fun t => f (X t) ^ 2 - ‖V t‖ ^ 2 / c ^ 2)
      (2 * f (X t₀) * inner ℝ (gf (X t₀)) (V t₀) - 2 * inner ℝ (V t₀) A / c ^ 2) t₀ := by
    have h1 := hfX.pow 2
    have h2 := (hV.norm_sq).div_const (c ^ 2)
    convert h1.sub h2 using 1
    push_cast; ring
  have hq0 : 0 < f (X t₀) ^ 2 - ‖V t₀‖ ^ 2 / c ^ 2 := by
    rw [hrel, norm_zero]; simp; exact pow_pos (hfpos _) 2
  have hcont : ContinuousAt (fun t => f (X t) ^ 2 - ‖V t‖ ^ 2 / c ^ 2) t₀ := hinner.continuousAt
  have hev : ∀ᶠ t in 𝓝 t₀, 0 < f (X t) ^ 2 - ‖V t‖ ^ 2 / c ^ 2 :=
    hcont.eventually (lt_mem_nhds hq0)
  have hqd := hinner.sqrt hq0.ne'
  have hqt0 : q t₀ = f (X t₀) := by
    simp only [hq_def, hrel, norm_zero]; simp [Real.sqrt_sq (hfpos _).le]
  have hqpos : 0 < q t₀ := by rw [hqt0]; exact hfpos _
  have hs : HasDerivAt (fun t => Es / (c ^ 2 * q t))
      (-(Es * (c ^ 2 * ((2 * f (X t₀) * inner ℝ (gf (X t₀)) (V t₀) - 2 * inner ℝ (V t₀) A / c ^ 2) /
        (2 * Real.sqrt (f (X t₀) ^ 2 - ‖V t₀‖ ^ 2 / c ^ 2))))) / (c ^ 2 * q t₀) ^ 2) t₀ := by
    have := (hqd.const_mul (c ^ 2)).inv (by positivity)
    have := this.const_mul Es
    convert this using 1
    · funext t; simp [div_eq_mul_inv, hq_def]
    · simp only [hq_def]; field_simp
  have hsV := hs.smul hV
  have hgev : (fun t => gradient (fun W => L (X t) W) (V t)) =ᶠ[𝓝 t₀] fun t => (Es / (c ^ 2 * q t)) • V t := by
    filter_upwards [hev] with t ht
    have hfun : (fun W => L (X t) W) = fun W => -Es * Real.sqrt (f (X t) ^ 2 - ‖W‖ ^ 2 / c ^ 2) :=
      funext fun W => hL (X t) W
    rw [hfun]
    exact (grad_V Es c (f (X t) ^ 2) hc (V t) ht).gradient
  have hEL' := hEL.congr_of_eventuallyEq hgev.symm
  have huniq := hEL'.unique hsV
  rw [hgX, hrel, smul_zero, add_zero, hqt0] at huniq
  -- `A = −c² f ∇f`
  have hA : A = -(c ^ 2 * f (X t₀)) • gf (X t₀) := by
    have hk : Es / (c ^ 2 * f (X t₀)) ≠ 0 := div_ne_zero hE (by have := hfpos (X t₀); positivity)
    have := congrArg (fun z => (Es / (c ^ 2 * f (X t₀)))⁻¹ • z) huniq
    simp only [smul_smul, inv_mul_cancel₀ hk, one_smul] at this
    rw [← this]
    congr 1
    have := hfpos (X t₀)
    field_simp
  have hglog := (grad_log hf hfpos (X t₀)).gradient
  have hfne : f (X t₀) ≠ 0 := (hfpos _).ne'
  refine ⟨hA, ?_, ?_⟩
  · rw [hglog, hA, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [hglog, hA, smul_smul, smul_neg, smul_smul, ← neg_smul, smul_smul]
    congr 1
    field_simp
