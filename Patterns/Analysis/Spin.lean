import Mathlib

/-!
# Patterns.Analysis.Spin (agent B, LEAN-2B)

The round spin space (S).

Contract claims (LEAN-1, B5): `S.HOPF` (S235-240 normalisation of the Hopf measure, S265 monomial
norm through `∫₀¹ t^q(1−t)^p dt = p!q!/(ℓ+1)!`), `S.FRINGE` (S282-287 doublet constructive port),
`S.CHART` (S299-309: chart forms on a projective line, curvature integral `2πQ`, exponential
return `Q = n s_*`, the weaker `j = 3/2` orbit test; S320 the bounded scalar), and the held-momentum
clock derivative of T297 (`T.CONNECT`).  D2 signatures `hopf_normalization`, `spin_highest_norm`,
`doublet_fringe`, `bounded_scalar`, `spin_clock_energy_derivative`.

Physical premises.  `S0` (A1-A3, OPL-0373/0378/0379; L2 UNTRACED) selects the round Geometry and
its measure; the Hopf coordinate expression of the normalised measure is taken from S238 as the
definition of `hopfIntegral` (identifying it with the normalised Haar measure of `SU(2)` is not
formalized).  `Slift` (C-LIFT/C-DOMAIN, L2 UNTRACED) is the premise that the phase comparison has
curvature `Q da/s_*` on every projective line; it appears only as the choice of the compared phase in
`complete_action_return`.  The time-dependent energy relation of the clock derivative uses the local
moving-clock dispersion of RP premise 2 (IMPORT), entered as the explicit function
`e ↦ ωe/√(e² + C²p²)`.
-/

namespace Patterns.Analysis.Spin

open Real Set Filter Topology intervalIntegral

/-! ## The Hopf measure (S235-240) -/

/-- S238: `∫ F dμ` with `dμ = sin η cos η/(2π²) dη dα dβ`, `0 ≤ η ≤ π/2`, `α, β ∈ [0, 2π]`. -/
noncomputable def hopfIntegral (F : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ η in (0:ℝ)..(π / 2), ∫ α in (0:ℝ)..(2 * π), ∫ β in (0:ℝ)..(2 * π),
    F η α β * (Real.sin η * Real.cos η / (2 * π ^ 2))

/-- For an integrand depending on `η` only, the two angle integrals give `(2π)²`. -/
lemma hopfIntegral_radial (f : ℝ → ℝ) :
    hopfIntegral (fun η _ _ => f η) = 2 * ∫ η in (0:ℝ)..(π / 2), f η * (Real.sin η * Real.cos η) := by
  unfold hopfIntegral
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext η
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp

/-- `S.HOPF`, S239 "The integral of the measure is one"; D2 `hopf_normalization`. -/
theorem hopf_normalization : hopfIntegral (fun _ _ _ => (1:ℝ)) = 1 := by
  rw [hopfIntegral_radial (fun _ => 1)]
  have : ∫ η in (0:ℝ)..(π / 2), (1:ℝ) * (Real.sin η * Real.cos η) = 1 / 2 := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 2) (f := Real.sin)
      (f' := Real.cos) (g := fun t => t) (fun x _ => Real.hasDerivAt_sin x)
      Real.continuous_cos.continuousOn continuous_id
    simp only [Real.sin_zero, Real.sin_pi_div_two, integral_id, Function.comp] at h
    rw [show (fun η => (1:ℝ) * (Real.sin η * Real.cos η)) = fun η => Real.sin η * Real.cos η by
      funext η; ring]
    rw [h]; norm_num
  rw [this]; norm_num

/-! ## The monomial norm (S265) -/

/-- S265: `∫₀¹ t^q (1 − t)^p dt = p! q!/(p + q + 1)!`. -/
theorem beta_integral (p q : ℕ) :
    ∫ t in (0:ℝ)..1, t ^ q * (1 - t) ^ p = (p.factorial * q.factorial : ℝ) / (p + q + 1).factorial := by
  induction p generalizing q with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero q), sub_zero, Nat.factorial_zero,
      Nat.cast_one, zero_add, one_mul]
    rw [Nat.factorial_succ]; push_cast
    have : (q.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  | succ p ih =>
    -- integrate by parts: u = (1 − t)^{p+1}, v′ = t^q
    have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (u := fun t => (1 - t) ^ (p + 1)) (v := fun t => t ^ (q + 1) / (q + 1))
      (u' := fun t => -((p + 1 : ℕ) : ℝ) * (1 - t) ^ p) (v' := fun t => t ^ q)
      (fun t _ => by
        have := ((hasDerivAt_id t).const_sub 1).pow (p + 1)
        convert this using 1
        · funext x; simp
        · simp; ring)
      (fun t _ => by
        have := (hasDerivAt_pow (q + 1) t).div_const ((q:ℝ) + 1)
        convert this using 1
        push_cast; field_simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have e1 : ∫ t in (0:ℝ)..1, t ^ q * (1 - t) ^ (p + 1) =
        ∫ t in (0:ℝ)..1, (1 - t) ^ (p + 1) * t ^ q := by congr 1; funext t; ring
    rw [e1, ibp]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero p), zero_mul, sub_zero, one_pow,
      zero_pow (Nat.succ_ne_zero q), zero_div, mul_zero]
    have e2 : ∫ t in (0:ℝ)..1, -((p + 1 : ℕ) : ℝ) * (1 - t) ^ p * (t ^ (q + 1) / (q + 1)) =
        -(((p + 1 : ℕ) : ℝ) / (q + 1)) * ∫ t in (0:ℝ)..1, t ^ (q + 1) * (1 - t) ^ p := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; field_simp
    rw [e2, ih (q + 1)]
    rw [show p + (q + 1) + 1 = (p + 1) + q + 1 by ring, Nat.factorial_succ p,
      Nat.factorial_succ q]
    push_cast
    field_simp
    ring

/-- S261: the normalised highest-weight monomial `Y = √((ℓ+1)!/(p!q!)) z₂^p z̄₁^q`,
`ℓ = p + q`, evaluated in Hopf coordinates `z₁ = cos η e^{iα}`, `z₂ = sin η e^{iβ}`. -/
noncomputable def highestMonomial (p q : ℕ) (η α β : ℝ) : ℂ :=
  (Real.sqrt ((p + q + 1).factorial / (p.factorial * q.factorial)) : ℂ) *
    ((Real.sin η : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) ^ p *
    (starRingEnd ℂ ((Real.cos η : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) ^ q

/-- `S.HOPF`, S261-265; D2 `spin_highest_norm`: `∫ |Y|² dμ = 1`. -/
theorem spin_highest_norm (p q : ℕ) :
    hopfIntegral (fun η α β => Complex.normSq (highestMonomial p q η α β)) = 1 := by
  set C : ℝ := (p + q + 1).factorial / (p.factorial * q.factorial) with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ η α β, Complex.normSq (highestMonomial p q η α β) =
      C * (Real.sin η ^ 2) ^ p * (Real.cos η ^ 2) ^ q := by
    intro η α β
    unfold highestMonomial
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hC0,
      map_pow, map_pow, Complex.normSq_conj, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal]
    have h1 : Complex.normSq (Complex.exp ((β : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
    have h2 : Complex.normSq (Complex.exp ((α : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [h1, h2]; ring
  simp_rw [hpt]
  rw [hopfIntegral_radial (fun η => C * (Real.sin η ^ 2) ^ p * (Real.cos η ^ 2) ^ q)]
  -- substitute `t = cos² η`
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 2)
    (g := fun t => t ^ q * (1 - t) ^ p) (f := fun η => Real.cos η ^ 2)
    (f' := fun η => -(2 * Real.cos η * Real.sin η))
    (fun x _ => by
      have := (Real.hasDerivAt_cos x).pow 2
      convert this using 1
      norm_num)
    (Continuous.continuousOn (by fun_prop)) (by fun_prop)
  simp only [Real.cos_zero, Real.cos_pi_div_two, one_pow,
    zero_pow (two_ne_zero)] at hsub
  have e : ∫ η in (0:ℝ)..(π / 2), C * (Real.sin η ^ 2) ^ p * (Real.cos η ^ 2) ^ q *
      (Real.sin η * Real.cos η) = -(C / 2) * ∫ η in (0:ℝ)..(π / 2),
        ((fun t => t ^ q * (1 - t) ^ p) ∘ fun η => Real.cos η ^ 2) η *
          -(2 * Real.cos η * Real.sin η) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext η
    simp only [Function.comp]
    rw [show 1 - Real.cos η ^ 2 = Real.sin η ^ 2 by rw [Real.sin_sq]]
    ring
  rw [e, hsub, intervalIntegral.integral_symm, beta_integral p q]
  rw [hC]
  have : (p.factorial : ℝ) * q.factorial ≠ 0 := by positivity
  have : ((p + q + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-! ## The doublet constructive port (S282-287) -/

/-- `S.FRINGE`, S284; D2 `doublet_fringe`: `|(1 + e^{−iθ/2})/2|² = cos²(θ/4)`. -/
theorem doublet_fringe (θ : ℝ) :
    Complex.normSq ((1 + Complex.exp (-Complex.I * (θ : ℂ) / 2)) / 2) = Real.cos (θ / 4) ^ 2 := by
  rw [show -Complex.I * (θ : ℂ) / 2 = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (1 + ((Real.cos (-(θ / 2)) : ℝ) + (Real.sin (-(θ / 2)) : ℝ) * Complex.I)) / 2 =
      (((1 + Real.cos (-(θ / 2))) / 2 : ℝ) : ℂ) + ((Real.sin (-(θ / 2)) / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.normSq_add_mul_I, Real.cos_neg, Real.sin_neg]
  rw [show θ / 2 = 2 * (θ / 4) by ring, Real.cos_two_mul, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq (θ / 4)
  linear_combination Real.cos (θ / 4) ^ 2 * this

/-- S287: the port fraction is `1, 0, 1` at `θ = 0, 2π, 4π`. -/
theorem doublet_fringe_values :
    Real.cos (0 / 4) ^ 2 = 1 ∧ Real.cos (2 * π / 4) ^ 2 = 0 ∧ Real.cos (4 * π / 4) ^ 2 = 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [show 2 * π / 4 = π / 2 by ring, Real.cos_pi_div_two]; norm_num
  · rw [show 4 * π / 4 = π by ring, Real.cos_pi]; norm_num

/-! ## The bounded scalar (S320) -/

/-- S320, first step: invariance under all left turns `Φ(g⁻¹U) = Φ(U)` gives `Φ(U) = Φ(1)`
(take `g = U`), in any group. -/
theorem invariant_is_constant {G : Type*} [Group G] {X : Type*} (Φ : G → X)
    (hinv : ∀ g U, Φ (g⁻¹ * U) = Φ U) (U : G) : Φ U = Φ 1 := by
  have := hinv U U
  rw [inv_mul_cancel] at this
  exact this.symm

/-- `S.CHART`, S320; D2 `bounded_scalar` (analytic core): a spatially constant spin wave solves
`Φ̈ = Ω² Δ_K Φ = 0`; if it is bounded for all time then `Φ̇ = 0`. -/
theorem bounded_scalar_velocity {φ φ' : ℝ → ℂ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' 0 t) (hb : ∃ C, ∀ t, ‖φ t‖ ≤ C) (t : ℝ) : φ' t = 0 := by
  -- `φ'` is constant
  have hconst : ∀ s, φ' s = φ' 0 := fun s =>
    is_const_of_deriv_eq_zero (fun s => (hφ' s).differentiableAt) (fun s => (hφ' s).deriv) s 0
  -- so `φ(s) = φ(0) + s φ'(0)`
  have hlin : ∀ s, φ s = φ 0 + (s : ℂ) * φ' 0 := by
    intro s
    have hd : ∀ x, HasDerivAt (fun x => φ x - (x : ℂ) * φ' 0) 0 x := by
      intro x
      have h1 := hφ x
      have h2 := ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (φ' 0))
      rw [hconst x] at h1
      convert h1.sub h2 using 1
      · funext y; simp
      · simp
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s 0
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at this
    linear_combination this
  obtain ⟨C, hC⟩ := hb
  rw [hconst t]
  by_contra hne
  have hpos : 0 < ‖φ' 0‖ := norm_pos_iff.2 hne
  -- choose `s` large: `‖φ(s)‖ ≥ s ‖φ'(0)‖ − ‖φ(0)‖ > C`
  set s : ℝ := (C + ‖φ 0‖ + 1) / ‖φ' 0‖ with hs
  have h1 := hC s
  rw [hlin s] at h1
  have h2 : ‖(s : ℂ) * φ' 0‖ ≤ ‖φ 0 + (s : ℂ) * φ' 0‖ + ‖φ 0‖ := by
    have := norm_sub_le (φ 0 + (s : ℂ) * φ' 0) (φ 0)
    simpa using this
  have hs0 : 0 ≤ s := by
    rw [hs]
    apply div_nonneg _ hpos.le
    have := (norm_nonneg (φ 0)).trans (hC 0)
    linarith [norm_nonneg (φ 0)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0, hs,
    div_mul_cancel₀ _ hpos.ne'] at h2
  linarith

/-- `S.CHART`, S320; D2 `bounded_scalar`: on the bounded scalar branch the spin velocity, the
energy `(I/2)(|Φ̇|² + Ω²|∇Φ|²)` and the action `−I Im(Φ̄ Φ̇)` vanish, given that the gradient
energy of a spatially constant wave is zero. -/
theorem bounded_scalar {φ φ' : ℝ → ℂ} (I Ω : ℝ) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' 0 t) (hb : ∃ C, ∀ t, ‖φ t‖ ≤ C) (gradSq : ℝ → ℝ)
    (hgrad : ∀ t, gradSq t = 0) (t : ℝ) :
    φ' t = 0 ∧ I / 2 * (‖φ' t‖ ^ 2 + Ω ^ 2 * gradSq t) = 0 ∧
      -I * (starRingEnd ℂ (φ t) * φ' t).im = 0 := by
  have hv := bounded_scalar_velocity hφ hφ' hb t
  refine ⟨hv, ?_, ?_⟩
  · rw [hv, hgrad t]; simp
  · rw [hv]; simp

/-! ## Chart forms, curvature integral and complete actions (S299-309) -/

/-- S302-303: on a projective line, `u_N = (cos(θ/2), e^{iφ} sin(θ/2))` has
`−i u_N† ∂_φ u_N = sin²(θ/2)`; `u_S = e^{−iφ} u_N` has `−cos²(θ/2)`; they differ by `1`
(the `dφ`-components of the two local connection forms). -/
theorem chart_connection_forms (θ φ : ℝ) :
    let e := Complex.exp ((φ : ℂ) * Complex.I)
    (-Complex.I * (starRingEnd ℂ (Real.cos (θ / 2) : ℂ) * 0 +
      starRingEnd ℂ (e * (Real.sin (θ / 2) : ℂ)) * (Complex.I * e * (Real.sin (θ / 2) : ℂ)))) =
      ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) ∧
    (Real.sin (θ / 2) ^ 2 - 1 = -(Real.cos (θ / 2) ^ 2)) := by
  intro e
  have he : starRingEnd ℂ e * e = 1 := by
    simp only [e]
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      show (φ : ℂ) * -Complex.I + (φ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  constructor
  · simp only [map_mul, Complex.conj_ofReal]
    rw [Complex.ofReal_pow]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(Complex.I ^ 2) * (Real.sin (θ / 2) : ℂ) ^ 2) * he -
      ((Real.sin (θ / 2) : ℂ) ^ 2) * hI
  · have := Real.sin_sq_add_cos_sq (θ / 2); linarith

/-- `S.CHART`, S303: the fixed-action curvature integral on a projective line is `2πQ` for every
`Q`. -/
theorem chart_curvature_integral (Q : ℝ) :
    (∫ _ in (0:ℝ)..2 * π, ∫ θ in (0:ℝ)..π, Q / 2 * Real.sin θ) = 2 * π * Q := by
  simp only [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma exp_mul_I_eq_one_iff (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = 1 ↔ Real.cos θ = 1 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, Complex.one_re, Complex.one_im, mul_zero,
    sub_zero, mul_one, add_zero, zero_add]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have := Real.sin_sq_add_cos_sq θ
    rw [h] at this
    nlinarith [sq_nonneg (Real.sin θ)]

/-- `S.CHART`, S305-307 (6): with C-LIFT comparing phases with curvature `Q da/s_*` (transition
`e^{iQφ/s_*}` around the equator), single-valuedness `e^{2πiQ/s_*} = 1` holds iff `Q ∈ s_*ℤ`; for a
positive packet this is `Q = n s_*` with `n ≥ 1`. -/
theorem complete_action_return (Q s : ℝ) (hs : 0 < s) (hQ : 0 < Q) :
    Complex.exp (((2 * π * Q / s : ℝ) : ℂ) * Complex.I) = 1 ↔ ∃ n : ℕ, 0 < n ∧ Q = n * s := by
  rw [exp_mul_I_eq_one_iff, Real.cos_eq_one_iff]
  have hpi : 0 < 2 * π := by positivity
  constructor
  · rintro ⟨m, hm⟩
    have hQm : Q = m * s := by field_simp at hm; linarith
    have hmpos : (0:ℝ) < m := by
      by_contra hle
      have : Q ≤ 0 := by rw [hQm]; exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hs.le
      linarith
    have hm0 : (0:ℤ) < m := by exact_mod_cast hmpos
    refine ⟨m.toNat, by omega, ?_⟩
    rw [hQm]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hm0.le).symm
  · rintro ⟨n, -, rfl⟩
    exact ⟨n, by push_cast; field_simp⟩

/-- `S.CHART`, S309: on the highest-weight rotation orbit at `j = 3/2` the connection
`dφ`-component is `Σ_k k |u_k|² = 3 sin²(θ/2)` (binomial weights), so the orbit alone tests
`3Q/s_* ∈ ℤ`; this is weaker than `Q/s_* ∈ ℤ`, e.g. at `Q = s_*/3`. -/
theorem three_halves_orbit (θ : ℝ) :
    (0 * (Real.cos (θ / 2) ^ 2) ^ 3 + 1 * (3 * (Real.cos (θ / 2) ^ 2) ^ 2 * Real.sin (θ / 2) ^ 2) +
      2 * (3 * Real.cos (θ / 2) ^ 2 * (Real.sin (θ / 2) ^ 2) ^ 2) +
      3 * (Real.sin (θ / 2) ^ 2) ^ 3 = 3 * Real.sin (θ / 2) ^ 2) := by
  have := Real.sin_sq_add_cos_sq (θ / 2)
  have h3 : (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) ^ 2 = 1 := by rw [this]; norm_num
  linear_combination (3 * Real.sin (θ / 2) ^ 2) * h3

theorem three_halves_weaker (s : ℝ) (hs : 0 < s) :
    (∃ m : ℤ, 3 * (s / 3) / s = m) ∧ ¬ (∃ m : ℤ, (s / 3) / s = m) := by
  constructor
  · exact ⟨1, by push_cast; field_simp⟩
  · rintro ⟨m, hm⟩
    have : (1:ℝ) / 3 = m := by rw [← hm]; field_simp
    have h3 : (3:ℝ) * m = 1 := by rw [← this]; norm_num
    have : (3 * m : ℤ) = 1 := by exact_mod_cast h3
    omega

/-- `S.CHART`, S313-315 (7): for a normalised eigenchannel of degree `ℓ` and weight `m` with
`Q = I ω |A|²` and `E = ω Q` (relations (4) of S274-277, whose derivation needs the round
Laplacian, target `S.ROUND`), the amplitude `A = √(n s_*/(Iω))` gives `Q = n s_*`,
`E = n s_* ω` and axial reading `m Q = m n s_*`. -/
theorem spin_witness_values {I ω s : ℝ} (hI : 0 < I) (hω : 0 < ω) (hs : 0 < s) (n : ℕ) (m : ℝ) :
    I * ω * Real.sqrt (n * s / (I * ω)) ^ 2 = n * s ∧
      ω * (I * ω * Real.sqrt (n * s / (I * ω)) ^ 2) = n * s * ω ∧
      m * (I * ω * Real.sqrt (n * s / (I * ω)) ^ 2) = m * (n * s) := by
  have h : I * ω * Real.sqrt (n * s / (I * ω)) ^ 2 = n * s := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  exact ⟨h, by rw [h]; ring, by rw [h]⟩

/-! ## The held-momentum clock derivative (T297) -/

/-- `T.CONNECT`, T297; D2 `spin_clock_energy_derivative`: at fixed total momentum,
`∂_e[(e/H) ω_S] = ω_S C²p²/H³` with `H = √(e² + C²p²)`, at `e = D > 0`. -/
theorem spin_clock_energy_derivative (D C p ω : ℝ) (hD : 0 < D) :
    HasDerivAt (fun e : ℝ => ω * e / Real.sqrt (e ^ 2 + C ^ 2 * p ^ 2))
      (ω * C ^ 2 * p ^ 2 / (Real.sqrt (D ^ 2 + C ^ 2 * p ^ 2)) ^ 3) D := by
  have hpos : 0 < D ^ 2 + C ^ 2 * p ^ 2 := by positivity
  have hs : 0 < Real.sqrt (D ^ 2 + C ^ 2 * p ^ 2) := Real.sqrt_pos.2 hpos
  have hin : HasDerivAt (fun e : ℝ => e ^ 2 + C ^ 2 * p ^ 2) (2 * D) D := by
    have := (hasDerivAt_pow 2 D).add_const (C ^ 2 * p ^ 2)
    convert this using 1; push_cast; ring
  have hsq := hin.sqrt hpos.ne'
  have hnum : HasDerivAt (fun e : ℝ => ω * e) ω D := by
    simpa using (hasDerivAt_id D).const_mul ω
  have := hnum.div hsq hs.ne'
  convert this using 1
  have h2 : Real.sqrt (D ^ 2 + C ^ 2 * p ^ 2) ^ 2 = D ^ 2 + C ^ 2 * p ^ 2 := Real.sq_sqrt hpos.le
  field_simp
  rw [h2]
  ring

end Patterns.Analysis.Spin

/-! ## Axiom audit -/

#print axioms Patterns.Analysis.Spin.hopfIntegral_radial
#print axioms Patterns.Analysis.Spin.hopf_normalization
#print axioms Patterns.Analysis.Spin.beta_integral
#print axioms Patterns.Analysis.Spin.spin_highest_norm
#print axioms Patterns.Analysis.Spin.doublet_fringe
#print axioms Patterns.Analysis.Spin.doublet_fringe_values
#print axioms Patterns.Analysis.Spin.invariant_is_constant
#print axioms Patterns.Analysis.Spin.bounded_scalar_velocity
#print axioms Patterns.Analysis.Spin.bounded_scalar
#print axioms Patterns.Analysis.Spin.chart_connection_forms
#print axioms Patterns.Analysis.Spin.chart_curvature_integral
#print axioms Patterns.Analysis.Spin.complete_action_return
#print axioms Patterns.Analysis.Spin.three_halves_orbit
#print axioms Patterns.Analysis.Spin.three_halves_weaker
#print axioms Patterns.Analysis.Spin.spin_witness_values
#print axioms Patterns.Analysis.Spin.spin_clock_energy_derivative
