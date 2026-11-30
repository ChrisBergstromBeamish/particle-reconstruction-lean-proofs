import Pilot.R.Leaves
import Patterns.Analysis.Spin
import Patterns.Analysis.Spectra
import Patterns.Finite.Algebra

/-!
# Pilot.R.SpinScalar: the bounded scalar and the Higgs occupancy (track R, 29 November 2026)

Faithful statements and closures for `S.CHART.scalar` (S320) and `I.OWNER.higgs.occupancy` (I349). The audit found
that agent B's `bounded_scalar` takes `φ″ = 0` and zero gradient energy as hypotheses, with `φ` a function of time
only and the invariance unused. Here the spin wave `Φ(τ, U)` lives on an abstract group (the spin space as `SU(2)`,
S230), read through any chart; equation (1) is written in the Hopf chart of S238 with its Laplace–Beltrami operator;
and invariance under all left turns, equation (1) and boundedness are the hypotheses, from which `Φ̈ = 0`, `Φ̇ = 0`
and `Q = E_sp = S = 0` are derived. The round Geometry is S0's (A1-A3, **UNTRACED**); the chart expression of the
metric and measure is S238's (agent B's `hopfIntegral`).
-/

open Real Set

namespace Pilot.R.SS

/-- The Laplace–Beltrami operator of `ds² = dη² + cos²η dα² + sin²η dβ²` (S238) in the Hopf chart:
`Δf = (1/(sin η cos η))∂_η(sin η cos η ∂_ηf) + (1/cos²η)∂_α²f + (1/sin²η)∂_β²f`. -/
noncomputable def lapHopf (F : ℝ → ℝ → ℝ → ℂ) (η α β : ℝ) : ℂ :=
  ((1 / (Real.sin η * Real.cos η) : ℝ) : ℂ) *
      deriv (fun e => ((Real.sin e * Real.cos e : ℝ) : ℂ) * deriv (fun e => F e α β) e) η +
    ((1 / Real.cos η ^ 2 : ℝ) : ℂ) * deriv (fun a => deriv (fun a => F η a β) a) α +
    ((1 / Real.sin η ^ 2 : ℝ) : ℂ) * deriv (fun b => deriv (fun b => F η α b) b) β

/-- The gradient energy density `|∇_KF|²` of the same metric. -/
noncomputable def gradSqHopf (F : ℝ → ℝ → ℝ → ℂ) (η α β : ℝ) : ℝ :=
  ‖deriv (fun e => F e α β) η‖ ^ 2 + ‖deriv (fun a => F η a β) α‖ ^ 2 / Real.cos η ^ 2 +
    ‖deriv (fun b => F η α b) β‖ ^ 2 / Real.sin η ^ 2

/-- S274 (4): `Q = −I Im⟨Φ, ∂_τΦ⟩` with the normalized Haar measure in the Hopf chart. -/
noncomputable def Qsp {G : Type*} (chart : ℝ → ℝ → ℝ → G) (Φ Φd : ℝ → G → ℂ) (I τ : ℝ) : ℝ :=
  -I * Patterns.Analysis.Spin.hopfIntegral
    (fun η α β => (starRingEnd ℂ (Φ τ (chart η α β)) * Φd τ (chart η α β)).im)

/-- S274 (4): `E_sp = (I/2)(‖∂_τΦ‖² + Ω²‖∇_KΦ‖²)`. -/
noncomputable def Esp {G : Type*} (chart : ℝ → ℝ → ℝ → G) (Φ Φd : ℝ → G → ℂ) (I Ω τ : ℝ) : ℝ :=
  I / 2 * Patterns.Analysis.Spin.hopfIntegral (fun η α β => ‖Φd τ (chart η α β)‖ ^ 2 +
    Ω ^ 2 * gradSqHopf (fun e a b => Φ τ (chart e a b)) η α β)

/-- The axis reading of a left-turn family `g(t)` (the generator of `T_{g(t)}Φ(U) = Φ(g(t)⁻¹U)` paired with `Φ`,
S280-281). -/
noncomputable def Saxis {G : Type*} [Group G] (chart : ℝ → ℝ → ℝ → G) (Φ : ℝ → G → ℂ) (I τ : ℝ)
    (g : ℝ → G) : ℝ :=
  -I * Patterns.Analysis.Spin.hopfIntegral
    (fun η α β => (starRingEnd ℂ (Φ τ (chart η α β)) * deriv (fun t => Φ τ ((g t)⁻¹ * chart η α β)) 0).im)

/-- The hypotheses of the scalar branch: `Φ` twice differentiable in time, equation (1) in the chart, invariance
under all left turns, boundedness for all time. -/
def ScalarBranch {G : Type*} [Group G] (chart : ℝ → ℝ → ℝ → G) (Φ Φd Φdd : ℝ → G → ℂ) (Ω : ℝ) : Prop :=
  (∀ τ U, HasDerivAt (fun t => Φ t U) (Φd τ U) τ) ∧ (∀ τ U, HasDerivAt (fun t => Φd t U) (Φdd τ U) τ) ∧
  (∀ τ η α β, η ∈ Ioo 0 (π / 2) →
    Φdd τ (chart η α β) = ((Ω ^ 2 : ℝ) : ℂ) * lapHopf (fun e a b => Φ τ (chart e a b)) η α β) ∧
  (∀ τ (g U : G), Φ τ (g⁻¹ * U) = Φ τ U) ∧ (∃ C, ∀ τ U, ‖Φ τ U‖ ≤ C)

lemma hopfIntegral_zero : Patterns.Analysis.Spin.hopfIntegral (fun _ _ _ => (0 : ℝ)) = 0 := by
  unfold Patterns.Analysis.Spin.hopfIntegral; simp

/-- The conclusions of the scalar branch. -/
lemma scalar_branch {G : Type*} [Group G] (chart : ℝ → ℝ → ℝ → G) (Φ Φd Φdd : ℝ → G → ℂ) (Ω : ℝ)
    (h : ScalarBranch chart Φ Φd Φdd Ω) :
    (∀ τ U, Φ τ U = Φ τ 1) ∧ (∀ τ U, Φdd τ U = 0) ∧ (∀ τ U, Φd τ U = 0) := by
  obtain ⟨hd, hdd, heq, hinv, hb⟩ := h
  have hconst : ∀ τ U, Φ τ U = Φ τ 1 := fun τ U =>
    Patterns.Analysis.Spin.invariant_is_constant (Φ τ) (hinv τ) U
  have hfun : ∀ U, (fun t => Φ t U) = fun t => Φ t 1 := fun U => funext fun t => hconst t U
  have hd1 : ∀ τ U, Φd τ U = Φd τ 1 := by
    intro τ U
    have := hd τ U
    rw [hfun U] at this
    exact this.unique (hd τ 1)
  have hdfun : ∀ U, (fun t => Φd t U) = fun t => Φd t 1 := fun U => funext fun t => hd1 t U
  have hdd1 : ∀ τ U, Φdd τ U = Φdd τ 1 := by
    intro τ U
    have := hdd τ U
    rw [hdfun U] at this
    exact this.unique (hdd τ 1)
  have hlap : ∀ τ η α β, lapHopf (fun e a b => Φ τ (chart e a b)) η α β = 0 := by
    intro τ η α β
    have : (fun e a b => Φ τ (chart e a b)) = fun _ _ _ => Φ τ 1 := by
      funext e a b; exact hconst τ _
    rw [this]
    simp [lapHopf]
  have hzero : ∀ τ, Φdd τ 1 = 0 := by
    intro τ
    have h4 : π / 4 ∈ Ioo 0 (π / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have := heq τ (π / 4) 0 0 h4
    rw [hlap, mul_zero, hdd1] at this
    exact this
  refine ⟨hconst, fun τ U => by rw [hdd1]; exact hzero τ, fun τ U => ?_⟩
  rw [hd1]
  obtain ⟨C, hC⟩ := hb
  refine Patterns.Analysis.Spin.bounded_scalar_velocity (φ := fun t => Φ t 1) (φ' := fun t => Φd t 1)
    (fun t => hd t 1) (fun t => ?_) ⟨C, fun t => hC t 1⟩ τ
  have := hdd t 1
  rwa [hzero t] at this

end Pilot.R.SS

open Pilot.R.SS

/-- **Faithful statement of `S.CHART.scalar`** (S320; S5, S330, S357, S364, S524 row 31, S715, S824, S832). Source:
"For `ℓ = k = 0`, invariance under all left turns implies `Φ(U) = Φ(1)` by taking `g = U`. Equation (1) gives
`Φ̈ = 0`. Boundedness for all time gives `Φ̇ = 0`, hence `Q = E_sp = S = 0`. This scalar is a valid bounded
spin-space configuration of a whole with energy elsewhere. No `n ≥ 1` in (7) realizes it." For a spin wave on the
group (any chart), twice differentiable in time, solving equation (1) `Φ̈ = Ω²Δ_KΦ` in the Hopf chart, invariant
under all left turns and bounded for all time: it is constant on the group, `Φ̈ = 0` and `Φ̇ = 0`; its `Q`, `E_sp`
and every axis reading `S` vanish; while every witness (7) with `n ≥ 1` has `Q = ns_* ≠ 0`. Audit (LEAN-3, M):
"Takes phi'' = 0 and zero gradient energy as hypotheses where S320 derives them from (1); phi is time-only,
invariance unused; S = 0 and 'no n >= 1 realizes it' not stated (findings A1)." -/
def Pilot.Faithful.S_CHART_scalar : Prop :=
  ∀ (G : Type) [Group G] (chart : ℝ → ℝ → ℝ → G) (Φ Φd Φdd : ℝ → G → ℂ) (I Ω : ℝ),
    ScalarBranch chart Φ Φd Φdd Ω →
    (∀ τ U, Φ τ U = Φ τ 1) ∧ (∀ τ U, Φdd τ U = 0) ∧ (∀ τ U, Φd τ U = 0) ∧
    (∀ τ, Qsp chart Φ Φd I τ = 0) ∧ (∀ τ, Esp chart Φ Φd I Ω τ = 0) ∧
    (∀ τ (g : ℝ → G), Saxis chart Φ I τ g = 0) ∧
    (∀ (n : ℕ) (I' ω s : ℝ), 0 < n → 0 < I' → 0 < ω → 0 < s →
      I' * ω * Real.sqrt (n * s / (I' * ω)) ^ 2 = n * s ∧ I' * ω * Real.sqrt (n * s / (I' * ω)) ^ 2 ≠ 0)

theorem Pilot.Closed.S_CHART_scalar : Pilot.Faithful.S_CHART_scalar := by
  intro G _ chart Φ Φd Φdd I Ω h
  obtain ⟨hc, hdd, hd⟩ := scalar_branch chart Φ Φd Φdd Ω h
  have hinv := h.2.2.2.1
  refine ⟨hc, hdd, hd, fun τ => ?_, fun τ => ?_, fun τ g => ?_, fun n I' ω s hn hI hω hs => ?_⟩
  · unfold Qsp; simp only [hd, mul_zero, Complex.zero_im]; rw [hopfIntegral_zero, mul_zero]
  · have hz : ∀ η α β, ‖Φd τ (chart η α β)‖ ^ 2 + Ω ^ 2 * gradSqHopf (fun e a b => Φ τ (chart e a b)) η α β =
        0 := by
      intro η α β
      have e1 : (fun e => Φ τ (chart e α β)) = fun _ => Φ τ 1 := funext fun e => hc τ _
      have e2 : (fun a => Φ τ (chart η a β)) = fun _ => Φ τ 1 := funext fun a => hc τ _
      have e3 : (fun b => Φ τ (chart η α b)) = fun _ => Φ τ 1 := funext fun b => hc τ _
      simp only [gradSqHopf, e1, e2, e3, deriv_const, norm_zero, hd]
      ring
    unfold Esp
    simp only [hz]
    rw [hopfIntegral_zero, mul_zero]
  · unfold Saxis
    have : ∀ η α β, (fun t => Φ τ ((g t)⁻¹ * chart η α β)) = fun _ => Φ τ (chart η α β) := by
      intro η α β; funext t; exact hinv τ (g t) _
    simp only [this, deriv_const, mul_zero, Complex.zero_im]
    rw [hopfIntegral_zero, mul_zero]
  · obtain ⟨e1, -, -⟩ := Patterns.Analysis.Spin.spin_witness_values hI hω hs n 0
    refine ⟨e1, ?_⟩
    rw [e1]
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity

/-! ## I.OWNER.higgs.occupancy -/

namespace Pilot.R.SS

/-- The inertia mode (1) `u = A√2cos n(θ − θ₀) cos(nν_Iτ + δ)` (I300): its time and angle derivatives. -/
noncomputable def uI_t (A ν δ θ₀ : ℝ) (n : ℕ) (τ θ : ℝ) : ℝ :=
  A * (Real.sqrt 2 * Real.cos (n * (θ - θ₀))) * (-(n * ν) * Real.sin (n * ν * τ + δ))
noncomputable def uI_θ (A ν δ θ₀ : ℝ) (n : ℕ) (τ θ : ℝ) : ℝ :=
  A * (-(Real.sqrt 2 * n) * Real.sin (n * (θ - θ₀))) * Real.cos (n * ν * τ + δ)

/-- I297: `E_* = (κ/2)∫(u_τ² + ν_I²u_θ²)dμ` of the mode. -/
noncomputable def EImode (κ ν A δ θ₀ : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  κ / 2 * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (uI_t A ν δ θ₀ n τ θ ^ 2 + ν ^ 2 * uI_θ A ν δ θ₀ n τ θ ^ 2))

lemma EImode_eq (κ ν A δ θ₀ : ℝ) {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    EImode κ ν A δ θ₀ n τ = κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2 := by
  obtain ⟨h1, h2⟩ := Patterns.Analysis.Spectra.profile_normalization hn θ₀
  have hpi : 0 < 2 * π := by positivity
  have h1' : ∫ θ in (0:ℝ)..(2 * π), (Real.sqrt 2 * Real.cos (n * (θ - θ₀))) ^ 2 = 2 * π := by
    rw [one_div_mul_eq_div, div_eq_iff hpi.ne'] at h1; linarith
  have h2' : ∫ θ in (0:ℝ)..(2 * π), (-(Real.sqrt 2 * n) * Real.sin (n * (θ - θ₀))) ^ 2 =
      2 * π * (n : ℝ) ^ 2 := by
    rw [one_div_mul_eq_div, div_eq_iff hpi.ne'] at h2; linarith
  have c1 : Continuous fun θ => (Real.sqrt 2 * Real.cos (n * (θ - θ₀))) ^ 2 := by fun_prop
  have c2 : Continuous fun θ => (-(Real.sqrt 2 * n) * Real.sin (n * (θ - θ₀))) ^ 2 := by fun_prop
  unfold EImode uI_t uI_θ
  have e : (fun θ => (A * (Real.sqrt 2 * Real.cos (n * (θ - θ₀))) * (-(n * ν) * Real.sin (n * ν * τ + δ))) ^ 2 +
      ν ^ 2 * (A * (-(Real.sqrt 2 * n) * Real.sin (n * (θ - θ₀))) * Real.cos (n * ν * τ + δ)) ^ 2) =
      fun θ => (A ^ 2 * (n * ν) ^ 2 * Real.sin (n * ν * τ + δ) ^ 2) *
          (Real.sqrt 2 * Real.cos (n * (θ - θ₀))) ^ 2 +
        (ν ^ 2 * A ^ 2 * Real.cos (n * ν * τ + δ) ^ 2) *
          (-(Real.sqrt 2 * n) * Real.sin (n * (θ - θ₀))) ^ 2 := by
    funext θ; ring
  rw [e, intervalIntegral.integral_add ((c1.const_mul _).intervalIntegrable _ _)
    ((c2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1', h2']
  have := Real.sin_sq_add_cos_sq (n * ν * τ + δ)
  have hpi0 : (2 * π) ≠ 0 := hpi.ne'
  have e2 : 1 / (2 * π) * (A ^ 2 * (n * ν) ^ 2 * Real.sin (n * ν * τ + δ) ^ 2 * (2 * π) +
      ν ^ 2 * A ^ 2 * Real.cos (n * ν * τ + δ) ^ 2 * (2 * π * n ^ 2)) =
      A ^ 2 * n ^ 2 * ν ^ 2 * (Real.sin (n * ν * τ + δ) ^ 2 + Real.cos (n * ν * τ + δ) ^ 2) := by
    field_simp
  rw [e2, this]; ring

end Pilot.R.SS

/-- **Faithful statement of `I.OWNER.higgs.occupancy`** (I349). Source: "On HG's bounded scalar branch the spin
profile is invariant under all left rotations, hence constant. Its frequency is zero. The bounded solution of
`Φ″ = 0` then has `Φ′ = 0`, so its spin energy is zero. On the two explicit centre actions a positive elementary
scalar rest invariant **requires an occupied inertia wave**. Thus `e_H = D_H` on this inventory and (1) gives the
preparation combination in the opening table." The spin store is a wave of the scalar branch (the hypotheses of
`S.CHART.scalar`), its energy computed by `S.CHART.scalar`'s functional; the inertia store is the mode (1), its
energy `E_*` computed from the field (I297, I300); HG's two-store inventory (`H_HG_inventory`, **UNTRACED**) gives
`D_H = E_sp + E_*`. Then `E_sp = 0`, `e_H = E_* = D_H`, the inertia wave is occupied when `D_H > 0`, and
`nν_I√κ|A| = √(2D_H)`. Audit (LEAN-3, M): "Source derives e_H=D_H from the bounded scalar (zero spin energy) and the
two-store inventory; Lean takes κA²n²ν²/2=D_H as hypothesis hE". -/
def Pilot.Faithful.I_OWNER_higgs_occupancy : Prop :=
  ∀ (G : Type) [Group G] (chart : ℝ → ℝ → ℝ → G) (Φ Φd Φdd : ℝ → G → ℂ) (I Ω κ ν A δ θ₀ DH τ : ℝ) (n : ℕ),
    ScalarBranch chart Φ Φd Φdd Ω → 0 < κ → 0 < ν → 0 < n →
    Pilot.Leaf.H_HG_inventory DH (Esp chart Φ Φd I Ω τ) (EImode κ ν A δ θ₀ n τ) → 0 < DH →
    (∀ θ, HasDerivAt (fun t => A * (Real.sqrt 2 * Real.cos (n * (θ - θ₀))) * Real.cos (n * ν * t + δ))
      (uI_t A ν δ θ₀ n τ θ) τ) ∧
    (∀ θ, HasDerivAt (fun x => A * (Real.sqrt 2 * Real.cos (n * (x - θ₀))) * Real.cos (n * ν * τ + δ))
      (uI_θ A ν δ θ₀ n τ θ) θ) ∧
    Esp chart Φ Φd I Ω τ = 0 ∧ EImode κ ν A δ θ₀ n τ = DH ∧ 0 < EImode κ ν A δ θ₀ n τ ∧
    κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2 = DH ∧ n * ν * Real.sqrt κ * |A| = Real.sqrt (2 * DH)

theorem Pilot.Closed.I_OWNER_higgs_occupancy : Pilot.Faithful.I_OWNER_higgs_occupancy := by
  intro G _ chart Φ Φd Φdd I Ω κ ν A δ θ₀ DH τ n h hκ hν hn hinv hD
  have hE0 : Esp chart Φ Φd I Ω τ = 0 :=
    (Pilot.Closed.S_CHART_scalar G chart Φ Φd Φdd I Ω h).2.2.2.2.1 τ
  have hEI : EImode κ ν A δ θ₀ n τ = DH := by
    unfold Pilot.Leaf.H_HG_inventory at hinv; rw [hE0, zero_add] at hinv; exact hinv.symm
  have hcomb : κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2 = DH := by rw [← hEI, EImode_eq κ ν A δ θ₀ hn τ]
  refine ⟨fun θ => ?_, fun θ => ?_, hE0, hEI, by rw [hEI]; exact hD, hcomb, ?_⟩
  · have := ((((hasDerivAt_id' τ).const_mul ((n : ℝ) * ν)).add_const δ).cos).const_mul
      (A * (Real.sqrt 2 * Real.cos (n * (θ - θ₀))))
    unfold uI_t; convert this using 1; ring
  · have := ((((hasDerivAt_id' θ).sub_const θ₀).const_mul (n : ℝ)).cos.const_mul (Real.sqrt 2)).const_mul A
      |>.mul_const (Real.cos (n * ν * τ + δ))
    unfold uI_θ; convert this using 1; ring
  · exact Patterns.Finite.Algebra.higgs_preparation_combination κ ν A n DH hκ hν
      (by exact_mod_cast hn) hcomb
