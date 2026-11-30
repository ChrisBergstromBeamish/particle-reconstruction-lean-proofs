import Mathlib

/-!
# Patterns.Analysis.Inertia (agent B, LEAN-2B)

The inertia circle (I).

Contract claims (LEAN-1, B5): `I.WAVE` (I309-322: zero energy on modal data, the standing-wave
energy and cycle action, the doubling map, every positive energy at every degree), `I.CENTRE`
(I324-330: the centre derivatives of the coupled action, along one external direction), `I.DECAY`
(I191: continuous survival `e^{−rpt}` with mean `1/(rp)`, discrete mean `Δ/p`).  D2 signatures
`inertia_positive_range`, `inertia_zero_iff`, `inertia_centre`.

Physical premises.  `I0` = IP1, IP2, IP4 (L2 UNTRACED) select the circle, the action and the
mean-zero domain.  `Icarry`: IP3 (`q = dτ/dt = √(1 − V²/C²)`, IMPORT from local special
relativity) and the uniform coupling `L = q L_*(u, u_t/q)` (UNTRACED) enter `CoupledAction` as its
definition.  The decay theorems use the two encounter models of DY (UNTRACED physical conditions)
as hypotheses.
-/

namespace Patterns.Analysis.Inertia

open Real Set Filter Topology MeasureTheory

/-! ## Modal energy (I309, I322) -/

/-- I309, I322: `E_* = Σ_j (κ/2)(r_j² + ω_j² x_j²)` on modal data vanishes exactly when every
quadrature vanishes (all `ω_j > 0`: the mean condition removes `n = 0`). -/
theorem inertia_zero_iff {κ : ℝ} (hκ : 0 < κ) (ω x r : ℕ → ℝ) (hω : ∀ j, 0 < ω j)
    (hs : Summable fun j => κ / 2 * (r j ^ 2 + ω j ^ 2 * x j ^ 2)) :
    (∑' j, κ / 2 * (r j ^ 2 + ω j ^ 2 * x j ^ 2)) = 0 ↔ ∀ j, x j = 0 ∧ r j = 0 := by
  have hnn : ∀ j, 0 ≤ κ / 2 * (r j ^ 2 + ω j ^ 2 * x j ^ 2) := fun j => by positivity
  constructor
  · intro h j
    have hall := (hasSum_zero_iff_of_nonneg hnn).1 (h ▸ hs.hasSum)
    have hj := congrFun hall j
    simp only [Pi.zero_apply] at hj
    have h1 : r j ^ 2 + ω j ^ 2 * x j ^ 2 = 0 := by
      rcases mul_eq_zero.1 hj with h | h
      · linarith
      · exact h
    have hw : 0 < ω j ^ 2 := by have := hω j; positivity
    have hx : x j ^ 2 = 0 := by nlinarith [sq_nonneg (r j), sq_nonneg (x j)]
    have hr : r j ^ 2 = 0 := by nlinarith [sq_nonneg (r j), sq_nonneg (x j)]
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 hx, pow_eq_zero_iff two_ne_zero |>.1 hr⟩
  · intro h
    have : (fun j => κ / 2 * (r j ^ 2 + ω j ^ 2 * x j ^ 2)) = fun _ => 0 := by
      funext j; rw [(h j).1, (h j).2]; ring
    rw [this, tsum_zero]

/-! ## The standing wave (I311-322, I355-363) -/

lemma integral_cos_int_two_pi (p : ℤ) (hp : p ≠ 0) (c : ℝ) :
    ∫ x in (0:ℝ)..(2 * π), Real.cos ((p:ℝ) * x - c) = 0 := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  have e : (fun x => Real.cos ((p:ℝ) * x - c)) =
      fun x => Real.cos c * Real.cos ((p:ℝ) * x) + Real.sin c * Real.sin ((p:ℝ) * x) := by
    funext x; rw [Real.cos_sub]; ring
  have i1 : ∫ x in (0:ℝ)..(2 * π), Real.cos ((p:ℝ) * x) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hp', integral_cos]
    have : Real.sin ((p:ℝ) * (2 * π)) = 0 := by
      rw [show (p:ℝ) * (2 * π) = ((2 * p : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi _
    simp [this]
  have i2 : ∫ x in (0:ℝ)..(2 * π), Real.sin ((p:ℝ) * x) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hp', integral_sin]
    simp [Real.cos_int_mul_two_pi]
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, i1, i2]
  · ring
  · exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      ).intervalIntegrable _ _
  · exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      ).intervalIntegrable _ _

lemma integral_cos_sq_nat {n : ℕ} (hn : 0 < n) (θ₀ : ℝ) :
    ∫ θ in (0:ℝ)..(2 * π), Real.cos (n * (θ - θ₀)) ^ 2 = π ∧
      ∫ θ in (0:ℝ)..(2 * π), Real.sin (n * (θ - θ₀)) ^ 2 = π := by
  have h2n : ((2 * n : ℕ) : ℤ) ≠ 0 := by omega
  have hz := integral_cos_int_two_pi ((2 * n : ℕ) : ℤ) h2n (2 * n * θ₀)
  have hcont : Continuous fun θ : ℝ => Real.cos ((((2 * n : ℕ) : ℤ) : ℝ) * θ - 2 * n * θ₀) := by
    fun_prop
  have ec : (fun θ : ℝ => Real.cos (n * (θ - θ₀)) ^ 2) =
      fun θ => 1 / 2 + Real.cos ((((2 * n : ℕ) : ℤ) : ℝ) * θ - 2 * n * θ₀) / 2 := by
    funext θ
    rw [Real.cos_sq, show (((2 * n : ℕ) : ℤ) : ℝ) * θ - 2 * n * θ₀ = 2 * (n * (θ - θ₀)) by
      push_cast; ring]
  have es : (fun θ : ℝ => Real.sin (n * (θ - θ₀)) ^ 2) =
      fun θ => 1 / 2 - Real.cos ((((2 * n : ℕ) : ℤ) : ℝ) * θ - 2 * n * θ₀) / 2 := by
    funext θ
    rw [Real.sin_sq, Real.cos_sq, show (((2 * n : ℕ) : ℤ) : ℝ) * θ - 2 * n * θ₀ =
      2 * (n * (θ - θ₀)) by push_cast; ring]
    ring
  constructor
  · rw [ec, intervalIntegral.integral_add intervalIntegrable_const
      ((hcont.div_const 2).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_div, hz, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    ring
  · rw [es, intervalIntegral.integral_sub intervalIntegrable_const
      ((hcont.div_const 2).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_div, hz, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    ring

/-- `I.WAVE`, I317-318, I360-362: the standing wave `u = A √2 cos n(θ − θ₀) cos(nν τ + δ)` has
energy `E_* = (κ/2) ∫ (u_τ² + ν² u_θ²) dμ = κ A² n² ν²/2` at every clock reading. -/
theorem standing_energy {κ ν A δ θ₀ τ : ℝ} {n : ℕ} (hn : 0 < n) :
    κ / 2 * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π),
      ((-(A * √2 * Real.cos (n * (θ - θ₀)) * (n * ν) * Real.sin (n * ν * τ + δ))) ^ 2 +
        ν ^ 2 * (-(A * √2 * n * Real.sin (n * (θ - θ₀)) * Real.cos (n * ν * τ + δ))) ^ 2)) =
      κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2 := by
  obtain ⟨hc, hs⟩ := integral_cos_sq_nat hn θ₀
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (fun θ => (-(A * √2 * Real.cos (n * (θ - θ₀)) * (n * ν) * Real.sin (n * ν * τ + δ))) ^ 2 +
      ν ^ 2 * (-(A * √2 * n * Real.sin (n * (θ - θ₀)) * Real.cos (n * ν * τ + δ))) ^ 2) =
      fun θ => (2 * A ^ 2 * n ^ 2 * ν ^ 2 * Real.sin (n * ν * τ + δ) ^ 2) *
          Real.cos (n * (θ - θ₀)) ^ 2 +
        (2 * A ^ 2 * n ^ 2 * ν ^ 2 * Real.cos (n * ν * τ + δ) ^ 2) *
          Real.sin (n * (θ - θ₀)) ^ 2 := by
    funext θ; simp only [neg_sq, mul_pow, h2]; ring
  have c1 : Continuous fun θ : ℝ => Real.cos (n * (θ - θ₀)) ^ 2 := by fun_prop
  have c2 : Continuous fun θ : ℝ => Real.sin (n * (θ - θ₀)) ^ 2 := by fun_prop
  rw [e, intervalIntegral.integral_add ((c1.const_mul _).intervalIntegrable _ _)
    ((c2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hc, hs]
  have hp := Real.sin_sq_add_cos_sq (n * ν * τ + δ)
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp
  linear_combination (κ * A ^ 2 * ν ^ 2) * hp

/-- `I.WAVE`, I319-322: the cycle action `J = (1/2π) ∮ p dz = E_*/(nν)` of the mode
`z = A cos D`, `p = −κ A nν sin D`. -/
theorem standing_action {κ ν A : ℝ} {n : ℕ} (hn : 0 < n) (hν : 0 < ν) :
    1 / (2 * π) * ∫ D in (0:ℝ)..(2 * π), (-(κ * A * n * ν * Real.sin D)) * (-(A * Real.sin D)) =
      (κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2) / (n * ν) := by
  have e : (fun D => (-(κ * A * n * ν * Real.sin D)) * (-(A * Real.sin D))) =
      fun D => (κ * A ^ 2 * n * ν) * Real.sin D ^ 2 := by funext D; ring
  rw [e, intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi, sub_zero, mul_one]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- I322: under `(n, A) ↦ (2n, A/2)` the energy is unchanged and the action halves. -/
theorem doubling (κ ν A : ℝ) (n : ℕ) (hn : 0 < n) (hν : 0 < ν) :
    κ * (A / 2) ^ 2 * ((2 * n : ℕ) : ℝ) ^ 2 * ν ^ 2 / 2 = κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2 ∧
      (κ * (A / 2) ^ 2 * ((2 * n : ℕ) : ℝ) ^ 2 * ν ^ 2 / 2) / (((2 * n : ℕ) : ℝ) * ν) =
        (κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2) / (n * ν) / 2 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  constructor
  · ring
  · field_simp

/-- I345: `E_*[2u] = 4 E_*[u]` for the quadratic energy. -/
theorem energy_double (κ ν : ℝ) (ut uθ : ℝ → ℝ) :
    κ / 2 * ∫ θ in (0:ℝ)..(2 * π), ((2 * ut θ) ^ 2 + ν ^ 2 * (2 * uθ θ) ^ 2) =
      4 * (κ / 2 * ∫ θ in (0:ℝ)..(2 * π), (ut θ ^ 2 + ν ^ 2 * uθ θ ^ 2)) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1; funext θ; ring

/-- `I.WAVE`, I355-365; D2 `inertia_positive_range`: at every degree `n ≥ 1` every positive energy
`e` is the energy `κ A² n² ν²/2` of a standing wave, with `A = √(2e/κ)/(nν)`. -/
theorem inertia_positive_range {κ ν : ℝ} (hκ : 0 < κ) (hν : 0 < ν) (n : ℕ) (hn : 0 < n) (e : ℝ)
    (he : 0 < e) : ∃ A : ℝ, κ * A ^ 2 * n ^ 2 * ν ^ 2 / 2 = e := by
  refine ⟨Real.sqrt (2 * e / κ) / (n * ν), ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-! ## The centre along one external direction (I324-330) -/

/-- IP3 (IMPORT) with the uniform coupling `L = q L_*(u, u_t/q)` (UNTRACED), at fixed laboratory
data `T = ∫ u_t² dμ`, `G = ∫ u_θ² dμ`, for centre velocity `V` along one external direction:
`L(V) = (κ/2)(T/q(V) − q(V) ν² G)`, `q(V) = √(1 − V²/C²)`. -/
structure CoupledAction where
  κ : ℝ
  ν : ℝ
  T : ℝ
  G : ℝ
  C : ℝ
  hC : 0 < C

namespace CoupledAction

variable (a : CoupledAction)

noncomputable def clock (V : ℝ) : ℝ := Real.sqrt (1 - V ^ 2 / a.C ^ 2)
noncomputable def lagrangian (V : ℝ) : ℝ := a.κ / 2 * (a.T / a.clock V - a.clock V * a.ν ^ 2 * a.G)
/-- The internal energy on the own clock, `u_τ = u_t/q`. -/
noncomputable def energy (V : ℝ) : ℝ := a.κ / 2 * (a.T / a.clock V ^ 2 + a.ν ^ 2 * a.G)
/-- `P = E_* V/(C² q)`. -/
noncomputable def momentum (V : ℝ) : ℝ := a.energy V * V / (a.C ^ 2 * a.clock V)
/-- `H = P V + (π u_t − L)`, the internal Legendre term being `κ T/q`. -/
noncomputable def hamiltonian (V : ℝ) : ℝ := a.momentum V * V + (a.κ * a.T / a.clock V - a.lagrangian V)

lemma inner_pos {V : ℝ} (hV : |V| < a.C) : 0 < 1 - V ^ 2 / a.C ^ 2 := by
  have hC := a.hC
  have : V ^ 2 < a.C ^ 2 := by
    have := sq_lt_sq' (by linarith [neg_abs_le V]) (lt_of_le_of_lt (le_abs_self V) hV)
    simpa using this
  rw [sub_pos, div_lt_one (by positivity)]; exact this

lemma clock_pos {V : ℝ} (hV : |V| < a.C) : 0 < a.clock V := Real.sqrt_pos.2 (a.inner_pos hV)

lemma clock_sq {V : ℝ} (hV : |V| < a.C) : a.clock V ^ 2 = 1 - V ^ 2 / a.C ^ 2 :=
  Real.sq_sqrt (a.inner_pos hV).le

lemma hasDerivAt_clock {V : ℝ} (hV : |V| < a.C) :
    HasDerivAt a.clock (-(V / (a.C ^ 2 * a.clock V))) V := by
  have hC := a.hC
  have h1 : HasDerivAt (fun W : ℝ => 1 - W ^ 2 / a.C ^ 2) (-(2 * V / a.C ^ 2)) V := by
    have := ((hasDerivAt_pow 2 V).div_const (a.C ^ 2)).const_sub 1
    convert this using 1; push_cast; ring
  have h2 := h1.sqrt (a.inner_pos hV).ne'
  have hs : Real.sqrt (1 - V ^ 2 / a.C ^ 2) ≠ 0 := (Real.sqrt_pos.2 (a.inner_pos hV)).ne'
  convert h2 using 1
  · rfl
  · show -(V / (a.C ^ 2 * Real.sqrt (1 - V ^ 2 / a.C ^ 2))) =
      -(2 * V / a.C ^ 2) / (2 * Real.sqrt (1 - V ^ 2 / a.C ^ 2))
    field_simp

/-- `I.CENTRE`, I324-327: differentiating the coupled action at fixed laboratory velocity of the
wave gives `∂_q L = −E_*` and the centre momentum `P = E_* V/(C² q)`. -/
theorem centre_derivatives {V : ℝ} (hV : |V| < a.C) :
    HasDerivAt (fun q => a.κ / 2 * (a.T / q - q * a.ν ^ 2 * a.G)) (-a.energy V) (a.clock V) ∧
      HasDerivAt a.lagrangian (a.momentum V) V := by
  have hq := a.clock_pos hV
  have hC := a.hC
  constructor
  · have := (((hasDerivAt_id (a.clock V)).inv hq.ne').const_mul a.T).sub
      ((hasDerivAt_id (a.clock V)).mul_const (a.ν ^ 2 * a.G)) |>.const_mul (a.κ / 2)
    convert this using 1
    · funext q; simp only [Pi.sub_apply, Pi.inv_apply, id, div_eq_mul_inv]; ring
    · unfold energy; simp only [id]; field_simp; ring
  · have hD := a.hasDerivAt_clock hV
    have := (((hD.inv hq.ne').const_mul a.T).sub (hD.mul_const (a.ν ^ 2 * a.G))).const_mul (a.κ / 2)
    unfold lagrangian
    convert this using 1
    · funext W; simp only [Pi.sub_apply, Pi.inv_apply, div_eq_mul_inv]; ring
    · unfold momentum energy; field_simp; ring

/-- `I.CENTRE`, I326-328; D2 `inertia_centre`: `H = P V + q E_* = E_*/q` and `H² − C² P² = E_*²`. -/
theorem inertia_centre {V : ℝ} (hV : |V| < a.C) :
    a.hamiltonian V = a.energy V / a.clock V ∧
      a.hamiltonian V ^ 2 - a.C ^ 2 * a.momentum V ^ 2 = a.energy V ^ 2 := by
  have hq := a.clock_pos hV
  have hq2 := a.clock_sq hV
  have hC := a.hC
  have hVsq : V ^ 2 = a.C ^ 2 * (1 - a.clock V ^ 2) := by rw [hq2]; field_simp; ring
  have hH : a.hamiltonian V = a.energy V / a.clock V := by
    unfold hamiltonian momentum lagrangian energy
    field_simp
    rw [hVsq]
    ring
  refine ⟨hH, ?_⟩
  rw [hH]
  unfold momentum
  field_simp
  rw [hVsq]
  ring

/-- `I.CENTRE`, I329-330: the rest derivative `∂P/∂V |_{V=0} = E_*(0)/C²`. -/
theorem rest_derivative : HasDerivAt a.momentum (a.energy 0 / a.C ^ 2) 0 := by
  have hC := a.hC
  have h0 : |(0:ℝ)| < a.C := by simpa using hC
  have hq0 : a.clock 0 = 1 := by unfold clock; simp
  have hD := a.hasDerivAt_clock h0
  have hqne : a.clock 0 ≠ 0 := by rw [hq0]; norm_num
  -- the coefficient `E_*/(C² q)` is differentiable at rest
  have hE : HasDerivAt a.energy
      (a.κ / 2 * (a.T * (-(2 * a.clock 0 * -(0 / (a.C ^ 2 * a.clock 0))) / (a.clock 0 ^ 2) ^ 2)))
      0 := by
    have := (((hD.pow 2).inv (pow_ne_zero 2 hqne)).const_mul a.T).add_const (a.ν ^ 2 * a.G)
      |>.const_mul (a.κ / 2)
    unfold energy
    convert this using 1
    · funext W; simp [div_eq_mul_inv]
    · simp
  have hden : HasDerivAt (fun W => a.C ^ 2 * a.clock W) (a.C ^ 2 * -(0 / (a.C ^ 2 * a.clock 0))) 0 :=
    hD.const_mul _
  have hcoef := hE.div hden (mul_ne_zero (by positivity) hqne)
  have := hcoef.mul (hasDerivAt_id (0:ℝ))
  unfold momentum
  convert this using 1
  · funext W; simp; ring
  · simp [hq0]

end CoupledAction

/-! ## Decay on the two encounter models (I191) -/

/-- I191: on DY's constant opportunity-rate and constant split-share branch the survival obeys
`S′ = −rp S`, `S(0) = 1`; then `S(t) = e^{−rpt}`. -/
theorem survival_exponential (r p : ℝ) (S : ℝ → ℝ) (hS : ∀ t, HasDerivAt S (-(r * p) * S t) t)
    (h0 : S 0 = 1) (t : ℝ) : S t = Real.exp (-(r * p) * t) := by
  have hd : ∀ x, HasDerivAt (fun x => S x * Real.exp ((r * p) * x)) 0 x := by
    intro x
    have h1 := (hS x).mul (((hasDerivAt_id x).const_mul (r * p)).exp)
    convert h1 using 1
    · funext y; simp
    · simp; ring
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  simp only [h0, mul_zero, Real.exp_zero, mul_one] at this
  have hpos : Real.exp ((r * p) * t) ≠ 0 := (Real.exp_pos _).ne'
  rw [show -(r * p) * t = -((r * p) * t) by ring, Real.exp_neg]
  field_simp
  linarith

/-- I191: the mean lifetime on the exponential branch, `∫₀^∞ S = 1/(rp)`. -/
theorem survival_mean {r p : ℝ} (hrp : 0 < r * p) :
    ∫ t in Ioi (0:ℝ), Real.exp (-(r * p) * t) = 1 / (r * p) := by
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp

/-- I191: on an equally spaced opportunity process (spacing `Δ`, split share `p ∈ (0, 1]` per
opportunity) the mean waiting time is `Σ_{k≥1} kΔ · p (1−p)^{k−1} = Δ/p`. -/
theorem discrete_mean {p Δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' n : ℕ, ((n:ℝ) + 1) * Δ * (p * (1 - p) ^ n) = Δ / p := by
  have hr : ‖(1 - p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have h1 := tsum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := tsum_geometric_of_norm_lt_one hr
  have s1 : Summable fun n : ℕ => (n:ℝ) * (1 - p) ^ n :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have s2 : Summable fun n : ℕ => (1 - p : ℝ) ^ n := summable_geometric_of_norm_lt_one hr
  have e : (fun n : ℕ => ((n:ℝ) + 1) * Δ * (p * (1 - p) ^ n)) =
      fun n : ℕ => (Δ * p) * ((n:ℝ) * (1 - p) ^ n + (1 - p) ^ n) := by funext n; ring
  rw [e, tsum_mul_left, s1.tsum_add s2, h1, h2]
  rw [show 1 - (1 - p) = p by ring]
  field_simp
  ring

end Patterns.Analysis.Inertia

/-! ## Axiom audit -/

#print axioms Patterns.Analysis.Inertia.inertia_zero_iff
#print axioms Patterns.Analysis.Inertia.standing_energy
#print axioms Patterns.Analysis.Inertia.standing_action
#print axioms Patterns.Analysis.Inertia.doubling
#print axioms Patterns.Analysis.Inertia.energy_double
#print axioms Patterns.Analysis.Inertia.inertia_positive_range
#print axioms Patterns.Analysis.Inertia.CoupledAction.centre_derivatives
#print axioms Patterns.Analysis.Inertia.CoupledAction.inertia_centre
#print axioms Patterns.Analysis.Inertia.CoupledAction.rest_derivative
#print axioms Patterns.Analysis.Inertia.survival_exponential
#print axioms Patterns.Analysis.Inertia.survival_mean
#print axioms Patterns.Analysis.Inertia.discrete_mean
