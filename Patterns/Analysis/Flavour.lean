import Mathlib

/-!
# Patterns.Analysis.Flavour (agent B, LEAN-2B)

The fixed-end flavour interval (F).

Contract claims (LEAN-1, B5): `F.WAVE` (F406-458: pure and two-line witnesses, shortest return),
`F.PORT` (F462-475 two-line comparison, F548-560 registered neutral copy and the signed phase
witness), `F.CLOCK` (F486-510 carried clock and flight phase), the zero reversal rate of a free or
uniformly rotated sharp electric tuple (F562-564) and the coupled two-mode fixture (F828).
D2 signatures `flavour_period_iff`, `two_line_fringe`, `registered_neutral_copy`,
`carried_flavour_clock`, `flight_phase`.

Physical premises.  `F0` = I-fl P1-P3 (L2 UNTRACED) selects the Form.  `Fport` = MX-P03/P04
(UNTRACED) identifies the squared comparison with a count; the theorems here prove the algebra of
the comparison and do not use the identification.  `Fcarry`: MX-P06 (UNTRACED: the carried store
has `H_F = γ E_F` and zero centre momentum at rest) and MX-P05 with RP premise 2 / H2 (IMPORT:
`γ = (1 − V²/c²)^{−1/2}`) enter as the named fields of `CarriedAction` and of `MX05Clock`.
MX-P07/P08 and AS-P11 (UNTRACED) assign the sharp tuples; they enter `zero_reversal_rate` only
through its hypotheses (free or uniformly rotated motion).
-/

namespace Patterns.Analysis.Flavour

open Real Complex Set Filter Topology

/-! ## The shortest full return (F475) -/

/-- Finite-energy flavour data in the complex quadratures `z_n = √(𝓘/2)(ω_n q_n + i r_n)`,
`|z_n|² = E_n` (F464). -/
structure FlavourFEModes where
  z : ℕ+ → ℂ
  summable : Summable fun n => ‖z n‖ ^ 2

/-- Free evolution `z_n(τ) = z_n(0) e^{−inΩτ}` (F464). -/
noncomputable def evolveF (Ω : ℝ) (t : ℝ) (x : FlavourFEModes) : ℕ+ → ℂ :=
  fun n => x.z n * Complex.exp (-(((n:ℝ) * Ω * t : ℝ) : ℂ) * I)

/-- The support of the state, as a set of integers. -/
def supp (x : FlavourFEModes) : Set ℤ := {k | ∃ n : ℕ+, (n:ℤ) = k ∧ x.z n ≠ 0}

/-- The greatest common divisor of the support: the generator of the ideal it spans in `ℤ`. -/
noncomputable def supportGCD (x : FlavourFEModes) : ℕ :=
  (Submodule.IsPrincipal.generator (Ideal.span (supp x))).natAbs

/-- The integers `k` with `k θ ∈ ℤ` form an ideal of `ℤ`. -/
def intIdeal (θ : ℝ) : Ideal ℤ where
  carrier := {k | ∃ m : ℤ, (k:ℝ) * θ = m}
  add_mem' := by
    rintro a b ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
    exact ⟨m₁ + m₂, by push_cast; rw [add_mul, h₁, h₂]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨m, h⟩
    exact ⟨c * m, by simp only [smul_eq_mul]; push_cast; rw [mul_assoc, h]⟩

lemma exp_neg_eq_one_iff (θ : ℝ) :
    Complex.exp (-((θ : ℝ) : ℂ) * I) = 1 ↔ ∃ m : ℤ, θ = m * (2 * π) := by
  rw [show -((θ : ℝ) : ℂ) * I = (((-θ) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, Complex.one_re, Complex.one_im, mul_zero,
    sub_zero, mul_one, add_zero, zero_add]
  constructor
  · rintro ⟨hc, -⟩
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hc
    exact ⟨-m, by push_cast; linarith⟩
  · rintro ⟨m, rfl⟩
    constructor
    · rw [show -((m:ℝ) * (2 * π)) = ((-m : ℤ) : ℝ) * (2 * π) by push_cast; ring]
      exact Real.cos_int_mul_two_pi _
    · rw [show -((m:ℝ) * (2 * π)) = ((-2 * m : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi _

/-- `F.WAVE`, F475; D2 `flavour_period_iff`: a nonempty state returns at clock time `t` exactly
when `t` is an integer multiple of `2π/(gΩ)`, `g` the greatest common divisor of the occupied
indices. -/
theorem flavour_period_iff {Ω : ℝ} (hΩ : 0 < Ω) (x : FlavourFEModes) (hx : ∃ n, x.z n ≠ 0)
    (t : ℝ) :
    evolveF Ω t x = x.z ↔ ∃ k : ℤ, t = (k:ℝ) * 2 * π / (supportGCD x * Ω) := by
  set θ := Ω * t / (2 * π) with hθ
  have hpi : 0 < 2 * π := by positivity
  -- a single index returns iff `n θ ∈ ℤ`
  have hone : ∀ n : ℕ+, x.z n ≠ 0 →
      (x.z n * Complex.exp (-(((n:ℝ) * Ω * t : ℝ) : ℂ) * I) = x.z n ↔ ((n:ℤ):ℤ) ∈ intIdeal θ) := by
    intro n hn
    constructor
    · intro h
      have h1 : Complex.exp (-(((n:ℝ) * Ω * t : ℝ) : ℂ) * I) = 1 := by
        have := mul_left_cancel₀ hn (h.trans (mul_one _).symm); exact this
      obtain ⟨m, hm⟩ := (exp_neg_eq_one_iff _).1 h1
      refine ⟨m, ?_⟩
      rw [hθ]; push_cast; field_simp; linarith
    · rintro ⟨m, hm⟩
      have : Complex.exp (-(((n:ℝ) * Ω * t : ℝ) : ℂ) * I) = 1 := by
        rw [exp_neg_eq_one_iff]
        refine ⟨m, ?_⟩
        rw [hθ] at hm; push_cast at hm; field_simp at hm; linarith
      rw [this, mul_one]
  -- the state returns iff the support lies in the ideal
  have hstate : evolveF Ω t x = x.z ↔ supp x ⊆ intIdeal θ := by
    constructor
    · intro h k hk
      obtain ⟨n, rfl, hn⟩ := hk
      exact (hone n hn).1 (congrFun h n)
    · intro h
      funext n
      by_cases hn : x.z n = 0
      · simp [evolveF, hn]
      · exact (hone n hn).2 (h ⟨n, rfl, hn⟩)
  -- the support lies in the ideal iff its generator does
  set gen := Submodule.IsPrincipal.generator (Ideal.span (supp x)) with hgen
  have hspan : Ideal.span (supp x) = Ideal.span {gen} :=
    (Ideal.span_singleton_generator _).symm
  have hiff : supp x ⊆ intIdeal θ ↔ gen ∈ intIdeal θ := by
    constructor
    · intro h
      have : Ideal.span (supp x) ≤ intIdeal θ := Ideal.span_le.2 h
      exact this (Submodule.IsPrincipal.generator_mem _)
    · intro h k hk
      have hk' : k ∈ Ideal.span {gen} := hspan ▸ Ideal.subset_span hk
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hk'
      exact (intIdeal θ).mul_mem_left c h
  -- the generator is nonzero
  have hgen0 : gen ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hx
    have : (n:ℤ) ∈ Ideal.span {gen} := hspan ▸ Ideal.subset_span ⟨n, rfl, hn⟩
    rw [h0, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at this
    have := n.pos
    omega
  have hg : (supportGCD x : ℝ) = |(gen : ℝ)| := by
    unfold supportGCD; rw [← hgen]
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hstate, hiff]
  constructor
  · rintro ⟨m, hm⟩
    -- `gen θ = m`, so `t = m 2π/(gen Ω)`; rewrite with `|gen|`
    rcases abs_cases (gen : ℝ) with ⟨habs, _⟩ | ⟨habs, _⟩
    · refine ⟨m, ?_⟩
      rw [hg, habs]
      have hgr : (gen : ℝ) ≠ 0 := by exact_mod_cast hgen0
      rw [hθ] at hm; field_simp; field_simp at hm; linarith
    · refine ⟨-m, ?_⟩
      rw [hg, habs]
      have hgr : (gen : ℝ) ≠ 0 := by exact_mod_cast hgen0
      rw [hθ] at hm; push_cast; field_simp; field_simp at hm; linarith
  · rintro ⟨k, hk⟩
    rcases abs_cases (gen : ℝ) with ⟨habs, _⟩ | ⟨habs, _⟩
    · refine ⟨k, ?_⟩
      rw [hg, habs] at hk
      have hgr : (gen : ℝ) ≠ 0 := by exact_mod_cast hgen0
      rw [hθ, hk]; field_simp
    · refine ⟨-k, ?_⟩
      rw [hg, habs] at hk
      have hgr : (gen : ℝ) ≠ 0 := by exact_mod_cast hgen0
      rw [hθ, hk]; push_cast; field_simp

/-- F475: the shortest full return of a nonempty state is `2π/(gΩ)`. -/
theorem shortest_return {Ω : ℝ} (hΩ : 0 < Ω) (x : FlavourFEModes) (hx : ∃ n, x.z n ≠ 0) :
    evolveF Ω (2 * π / (supportGCD x * Ω)) x = x.z ∧
      ∀ t, 0 < t → evolveF Ω t x = x.z → 2 * π / (supportGCD x * Ω) ≤ t := by
  have hgpos : (0:ℝ) < supportGCD x := by
    have : supportGCD x ≠ 0 := by
      intro h0
      obtain ⟨n, hn⟩ := hx
      have key := (flavour_period_iff hΩ x ⟨n, hn⟩ 0).1 (by funext m; simp [evolveF])
      unfold supportGCD at h0
      rw [Int.natAbs_eq_zero] at h0
      have : (n:ℤ) ∈ Ideal.span (supp x) := Ideal.subset_span ⟨n, rfl, hn⟩
      rw [← Ideal.span_singleton_generator (Ideal.span (supp x)), h0,
        Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at this
      have := n.pos; omega
    exact_mod_cast Nat.pos_of_ne_zero this
  refine ⟨(flavour_period_iff hΩ x hx _).2 ⟨1, by ring⟩, fun t ht h => ?_⟩
  obtain ⟨k, hk⟩ := (flavour_period_iff hΩ x hx t).1 h
  have hden : 0 < (supportGCD x : ℝ) * Ω := mul_pos hgpos hΩ
  have hkpos : (0:ℝ) < k := by
    by_contra hle
    have : (k:ℝ) * 2 * π / (supportGCD x * Ω) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by have := Real.pi_pos; nlinarith [not_lt.1 hle])
        hden.le
    linarith
  have hk1 : (1:ℝ) ≤ k := by
    have : (0:ℤ) < k := by exact_mod_cast hkpos
    exact_mod_cast this
  rw [hk]
  apply div_le_div_of_nonneg_right _ hden.le
  nlinarith [Real.pi_pos]

/-! ## Witnesses and the two-line comparison (F450-475, F550) -/

/-- F550: at any `U > 0`, the pure wave of index `n` with `A_n = √(2U/𝓘)/ω_n` has energy
`E_n = (𝓘/2) ω_n² A_n² = U`, for every positive `n`. -/
theorem pure_wave_energy {I U ω : ℝ} (hI : 0 < I) (hU : 0 < U) (hω : 0 < ω) :
    I / 2 * ω ^ 2 * (Real.sqrt (2 * U / I) / ω) ^ 2 = U := by
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- F452-454: the two-line witness `A_j = √(U/𝓘)/ω_j` has `E_j = U/2` and `J_j = U/(2ω_j)`. -/
theorem two_line_witness {I U ω : ℝ} (hI : 0 < I) (hU : 0 < U) (hω : 0 < ω) :
    I / 2 * ω ^ 2 * (Real.sqrt (U / I) / ω) ^ 2 = U / 2 ∧
      I * ω * (Real.sqrt (U / I) / ω) ^ 2 / 2 = U / (2 * ω) := by
  rw [div_pow, Real.sq_sqrt (by positivity)]
  constructor <;> field_simp

/-- The port amplitude `A_bs(τ) = Σ_j \bar b_j s_j e^{−ijΩτ}` of normalised source and detector rows
on a finite set of lines (F466). -/
noncomputable def portAmplitude (Ω : ℝ) (S : Finset ℕ) (s b : ℕ → ℂ) (τ : ℝ) : ℂ :=
  ∑ j ∈ S, starRingEnd ℂ (b j) * s j * Complex.exp (-(((j:ℝ) * Ω * τ : ℝ) : ℂ) * I)

/-- The squared comparison `|A_bs|²`. -/
noncomputable def portIntensity (Ω : ℝ) (S : Finset ℕ) (s b : ℕ → ℂ) (τ : ℝ) : ℝ :=
  Complex.normSq (portAmplitude Ω S s b τ)

lemma normSq_one_sub_exp (θ : ℝ) :
    Complex.normSq (1 - Complex.exp (-((θ : ℝ) : ℂ) * I)) = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [show -((θ : ℝ) : ℂ) * I = (((-θ) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (1:ℂ) - ((Real.cos (-θ) : ℝ) + (Real.sin (-θ) : ℝ) * I) =
      ((1 - Real.cos (-θ) : ℝ) : ℂ) + ((-Real.sin (-θ) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.normSq_add_mul_I, Real.cos_neg, Real.sin_neg, neg_neg]
  rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show 2 * (θ / 2) / 2 = θ / 2 by ring]
  linear_combination (4 * Real.cos (θ / 2) ^ 2 - 4) * this

/-- The balanced source row `s = (1, 1)/√2` on lines `1` and `1 + d` (F470). -/
noncomputable def balancedSource (d : ℕ) (j : ℕ) : ℂ :=
  if j = 1 ∨ j = 1 + d then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- The balanced detector row `b = (1, −1)/√2` on lines `1` and `1 + d` (F470). -/
noncomputable def balancedDetector (d : ℕ) (j : ℕ) : ℂ :=
  if j = 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else if j = 1 + d then ((-(1 / Real.sqrt 2) : ℝ) : ℂ)
    else 0

lemma balanced_products (d : ℕ) (hd : 0 < d) :
    starRingEnd ℂ (balancedDetector d 1) * balancedSource d 1 = 1 / 2 ∧
      starRingEnd ℂ (balancedDetector d (1 + d)) * balancedSource d (1 + d) = -(1 / 2) := by
  have hne : (1 + d : ℕ) ≠ 1 := by omega
  have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  unfold balancedDetector balancedSource
  simp only [true_or, or_true, ite_true, hne, ite_false, Complex.conj_ofReal]
  constructor
  · rw [← Complex.ofReal_mul, h2]; push_cast; ring
  · rw [← Complex.ofReal_mul, neg_mul, h2]; push_cast; ring

/-- `F.PORT`, F470-473; D2 `two_line_fringe`: for `s = (1,1)/√2`, `b = (1,−1)/√2` on lines `1` and
`1 + d`, `|A_bs(τ)|² = sin²(dΩτ/2)`. -/
theorem two_line_fringe (Ω : ℝ) (d : ℕ) (hd : 0 < d) (τ : ℝ) :
    portIntensity Ω {1, 1 + d} (balancedSource d) (balancedDetector d) τ =
      Real.sin (d * Ω * τ / 2) ^ 2 := by
  have hne : (1:ℕ) ≠ 1 + d := by omega
  obtain ⟨k1, k2⟩ := balanced_products d hd
  have hamp : portAmplitude Ω {1, 1 + d} (balancedSource d) (balancedDetector d) τ =
      (1 / 2 : ℂ) * Complex.exp (-((((1:ℕ):ℝ) * Ω * τ : ℝ) : ℂ) * I) *
        (1 - Complex.exp (-(((d:ℝ) * Ω * τ : ℝ) : ℂ) * I)) := by
    unfold portAmplitude
    rw [Finset.sum_pair hne, k1, k2,
      show -((((1 + d : ℕ):ℝ) * Ω * τ : ℝ) : ℂ) * I = -((((1:ℕ):ℝ) * Ω * τ : ℝ) : ℂ) * I +
        -((((d:ℝ) * Ω * τ : ℝ) : ℂ) * I) by push_cast; ring, Complex.exp_add]
    ring
  have hunit : Complex.normSq (Complex.exp (-((((1:ℕ):ℝ) * Ω * τ : ℝ) : ℂ) * I)) = 1 := by
    rw [show -((((1:ℕ):ℝ) * Ω * τ : ℝ) : ℂ) * I = (((-(((1:ℕ):ℝ) * Ω * τ)) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  unfold portIntensity
  rw [hamp, Complex.normSq_mul, Complex.normSq_mul, hunit, normSq_one_sub_exp]
  rw [show Complex.normSq (1 / 2 : ℂ) = 1 / 4 by
    rw [Complex.normSq_div, Complex.normSq_one, show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl,
      Complex.normSq_ofReal]; norm_num]
  rw [show (d:ℝ) * Ω * τ / 2 = (d:ℝ) * Ω * τ / 2 from rfl]
  ring

/-- F475: "A single shared line gives a constant." -/
theorem single_line_constant (Ω : ℝ) (j : ℕ) (s b : ℕ → ℂ) (τ : ℝ) :
    portIntensity Ω {j} s b τ = Complex.normSq (starRingEnd ℂ (b j) * s j) := by
  unfold portIntensity portAmplitude
  rw [Finset.sum_singleton, Complex.normSq_mul,
    show -(((j:ℝ) * Ω * τ : ℝ) : ℂ) * I = (((-((j:ℝ) * Ω * τ)) : ℝ) : ℂ) * I by push_cast; ring]
  rw [show Complex.normSq (Complex.exp ((((-((j:ℝ) * Ω * τ)) : ℝ) : ℂ) * I)) = 1 by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num, mul_one]

/-! ## The registered neutral electric copy (F552-558, T274-278) -/

/-- `F.PORT`, F552-558, `T.CONNECT` T274-278; D2 `registered_neutral_copy`.  At one clock reading,
let the flavour wave have value `U`, velocity `Ud` and gradient `Ux` on `[0, L_F]`, and set
`u_Q(ξ) = √(𝓘/(α_Q L_Q)) e U(L_F ξ/L_Q)` for a unit vector `e` of the value plane, with the
same scaling of the velocity.  With matched speeds `v_Q/L_Q = v_F/L_F`:
the copy vanishes at both ends when `U` does, has gradient `√(𝓘/(α_Q L_Q)) (L_F/L_Q) e Ux`,
the same energy, and zero circulation pointwise. -/
theorem registered_neutral_copy {I αQ LQ LF vQ vF : ℝ} (hI : 0 < I) (hα : 0 < αQ)
    (hLQ : 0 < LQ) (hLF : 0 < LF) (hv : vQ / LQ = vF / LF) (e₁ e₂ : ℝ) (he : e₁ ^ 2 + e₂ ^ 2 = 1)
    {U Ud Ux : ℝ → ℝ} (hU : ∀ y, HasDerivAt U (Ux y) y) (h0 : U 0 = 0) (hL : U LF = 0) :
    let c := Real.sqrt (I / (αQ * LQ))
    (c * e₁ * U (LF * 0 / LQ) = 0 ∧ c * e₁ * U (LF * LQ / LQ) = 0) ∧
    (∀ ξ, HasDerivAt (fun ξ => c * e₁ * U (LF * ξ / LQ)) (c * e₁ * (LF / LQ) * Ux (LF * ξ / LQ)) ξ) ∧
    αQ / 2 * ∫ ξ in (0:ℝ)..LQ, ((c * e₁ * Ud (LF * ξ / LQ)) ^ 2 + (c * e₂ * Ud (LF * ξ / LQ)) ^ 2 +
      vQ ^ 2 * ((c * e₁ * (LF / LQ) * Ux (LF * ξ / LQ)) ^ 2 +
        (c * e₂ * (LF / LQ) * Ux (LF * ξ / LQ)) ^ 2)) =
      I / 2 * (1 / LF * ∫ y in (0:ℝ)..LF, (Ud y ^ 2 + vF ^ 2 * Ux y ^ 2)) ∧
    (∀ ξ, (c * e₁ * U (LF * ξ / LQ)) * (c * e₂ * Ud (LF * ξ / LQ)) -
      (c * e₂ * U (LF * ξ / LQ)) * (c * e₁ * Ud (LF * ξ / LQ)) = 0) := by
  intro c
  have hc2 : c ^ 2 = I / (αQ * LQ) := Real.sq_sqrt (by positivity)
  refine ⟨⟨by rw [mul_zero, zero_div, h0, mul_zero], by rw [mul_div_assoc, div_self hLQ.ne',
    mul_one, hL, mul_zero]⟩, fun ξ => ?_, ?_, fun ξ => by ring⟩
  · have hs : HasDerivAt (fun ξ : ℝ => LF * ξ / LQ) (LF / LQ) ξ := by
      have := ((hasDerivAt_id ξ).const_mul LF).div_const LQ
      simpa using this
    have := ((hU (LF * ξ / LQ)).comp ξ hs).const_mul (c * e₁)
    exact this.congr_deriv (by ring)
  · -- pointwise: the integrand is `c² (Ud² + v_F² Ux²)` at the rescaled point
    have hvv : vQ ^ 2 * (LF / LQ) ^ 2 = vF ^ 2 := by
      have : vQ * (LF / LQ) = vF := by field_simp at hv ⊢; linarith
      rw [← this]; ring
    have e : ∀ ξ, (c * e₁ * Ud (LF * ξ / LQ)) ^ 2 + (c * e₂ * Ud (LF * ξ / LQ)) ^ 2 +
        vQ ^ 2 * ((c * e₁ * (LF / LQ) * Ux (LF * ξ / LQ)) ^ 2 +
          (c * e₂ * (LF / LQ) * Ux (LF * ξ / LQ)) ^ 2) =
        c ^ 2 * (fun y => Ud y ^ 2 + vF ^ 2 * Ux y ^ 2) (LF / LQ * ξ) := by
      intro ξ
      simp only
      rw [show LF * ξ / LQ = LF / LQ * ξ by ring, ← hvv]
      linear_combination (c ^ 2 * (Ud (LF / LQ * ξ) ^ 2 + vQ ^ 2 * (LF / LQ) ^ 2 *
        Ux (LF / LQ * ξ) ^ 2)) * he
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun y => Ud y ^ 2 + vF ^ 2 * Ux y ^ 2)
        (div_ne_zero hLF.ne' hLQ.ne'), smul_eq_mul, mul_zero,
      show LF / LQ * LQ = LF by field_simp, hc2]
    field_simp

/-! ## The signed phase witness `Re(z₁² z̄₂)` (F560) -/

/-- F560: `C = Re(z₁² z̄₂)` is constant in free motion, since `2ω₁ = ω₂`. -/
theorem phase_witness_constant (Ω t : ℝ) (z₁ z₂ : ℂ) :
    (( z₁ * Complex.exp (-(((1:ℝ) * Ω * t : ℝ) : ℂ) * I)) ^ 2 *
      starRingEnd ℂ (z₂ * Complex.exp (-(((2:ℝ) * Ω * t : ℝ) : ℂ) * I))).re =
      (z₁ ^ 2 * starRingEnd ℂ z₂).re := by
  have hE : (Complex.exp (-(((1:ℝ) * Ω * t : ℝ) : ℂ) * I)) ^ 2 *
      starRingEnd ℂ (Complex.exp (-(((2:ℝ) * Ω * t : ℝ) : ℂ) * I)) = 1 := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, sq,
      ← Complex.exp_add, ← Complex.exp_add]
    rw [show -(((1:ℝ) * Ω * t : ℝ) : ℂ) * I + -(((1:ℝ) * Ω * t : ℝ) : ℂ) * I +
      -(((2:ℝ) * Ω * t : ℝ) : ℂ) * -I = 0 by push_cast; ring, Complex.exp_zero]
  have e : (z₁ * Complex.exp (-(((1:ℝ) * Ω * t : ℝ) : ℂ) * I)) ^ 2 *
      starRingEnd ℂ (z₂ * Complex.exp (-(((2:ℝ) * Ω * t : ℝ) : ℂ) * I)) =
      z₁ ^ 2 * starRingEnd ℂ z₂ * ((Complex.exp (-(((1:ℝ) * Ω * t : ℝ) : ℂ) * I)) ^ 2 *
        starRingEnd ℂ (Complex.exp (-(((2:ℝ) * Ω * t : ℝ) : ℂ) * I))) := by
    rw [map_mul]; ring
  rw [e, hE, mul_one]

/-- F560: reflection of the interval `ξ ↦ L − ξ` multiplies the `n`-th sine profile by
`(−1)^{n+1}`; in particular it keeps `φ₁` and reverses `φ₂`, so it keeps `z₁`, reverses `z₂`, and
reverses `C = Re(z₁² z̄₂)`. -/
theorem reflection_sign {L : ℝ} (hL : 0 < L) (n : ℕ) (ξ : ℝ) :
    Real.sin (n * π / L * (L - ξ)) = (-1) ^ (n + 1) * Real.sin (n * π / L * ξ) := by
  rw [show (n:ℝ) * π / L * (L - ξ) = n * π - n * π / L * ξ by field_simp, Real.sin_sub,
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

theorem reflection_reverses_witness (z₁ z₂ : ℂ) :
    (z₁ ^ 2 * starRingEnd ℂ (-z₂)).re = -(z₁ ^ 2 * starRingEnd ℂ z₂).re := by
  rw [map_neg, mul_neg, Complex.neg_re]

/-! ## The carried flavour clock and the flight phase (F486-510) -/

/-- MX-P05 with RP premise 2 / H2 (IMPORT): the external moving-body comparison
`γ(V) = (1 − V²/c²)^{−1/2}`. -/
structure MX05Clock where
  c : ℝ
  hc : 0 < c

noncomputable def MX05Clock.gamma (r : MX05Clock) (V : ℝ) : ℝ := 1 / Real.sqrt (1 - V ^ 2 / r.c ^ 2)

/-- A carried flavour store on the laboratory clock: clock ratio `g(V) = dτ_F/dt`, the fixed
laboratory-time wave data through `T = ∫ u_t² dμ` and `G = ∫ u_ξ² dμ`, and the MX-P06 premises
(UNTRACED): `H_F = γ E_F` with an occupied store (`E_F ≠ 0`), and zero centre momentum at rest. -/
structure CarriedAction (r : MX05Clock) where
  I : ℝ
  v : ℝ
  T : ℝ
  G : ℝ
  g : ℝ → ℝ
  g' : ℝ → ℝ
  hg : ∀ V, |V| < r.c → HasDerivAt g (g' V) V
  gpos : ∀ V, |V| < r.c → 0 < g V

namespace CarriedAction

variable {r : MX05Clock} (a : CarriedAction r)

/-- `𝓛_F = (𝓘/2) ∫ (u_t²/g − g v² u_ξ²) dμ` at fixed wave and laboratory wave velocity (F494). -/
noncomputable def lagrangian (V : ℝ) : ℝ := a.I / 2 * (a.T / a.g V - a.g V * a.v ^ 2 * a.G)

/-- `E_F = (𝓘/2) ∫ (u_τ² + v² u_ξ²) dμ` with `u_τ = u_t/g`. -/
noncomputable def storeEnergy (V : ℝ) : ℝ := a.I / 2 * (a.T / a.g V ^ 2 + a.v ^ 2 * a.G)

/-- `p_F = ∂𝓛_F/∂V`. -/
noncomputable def momentum (V : ℝ) : ℝ := -a.g' V * a.storeEnergy V

/-- `H_F = p_F V + (π u_t − 𝓛_F)`, the internal Legendre transform being `𝓘T/g − 𝓛_F`. -/
noncomputable def hamiltonian (V : ℝ) : ℝ := a.momentum V * V + (a.I * a.T / a.g V - a.lagrangian V)

/-- F497: the velocity derivative of `𝓛_F` at fixed wave and laboratory wave velocity is
`p_F = −g′ E_F`, and `H_F = (g − V g′) E_F`. -/
theorem momentum_hamiltonian (V : ℝ) (hV : |V| < r.c) :
    HasDerivAt a.lagrangian (a.momentum V) V ∧
      a.hamiltonian V = (a.g V - V * a.g' V) * a.storeEnergy V := by
  have hgV := a.gpos V hV
  constructor
  · have h1 := ((a.hg V hV).inv hgV.ne').const_mul a.T
    have h2 := ((a.hg V hV).mul_const (a.v ^ 2 * a.G))
    have := (h1.sub h2).const_mul (a.I / 2)
    unfold lagrangian momentum storeEnergy
    convert this using 1
    · funext W; simp only [Pi.sub_apply, Pi.inv_apply, div_eq_mul_inv]; ring
    · field_simp; ring
  · unfold hamiltonian momentum storeEnergy lagrangian
    field_simp
    ring

end CarriedAction

/-- `F.CLOCK`, F497; D2 `carried_flavour_clock`: on MX-P06 (`H_F = γ E_F` for the occupied store,
zero centre momentum at rest) and MX-P05/RP2 (`γ = (1 − V²/c²)^{−1/2}`), the clock ratio of the
carried store is `g(V) = √(1 − V²/c²) = 1/γ` at every `|V| < c`. -/
theorem carried_flavour_clock (r : MX05Clock) (a : CarriedAction r)
    (hocc : ∀ V, |V| < r.c → a.storeEnergy V ≠ 0)
    (hP06 : ∀ V, |V| < r.c → a.hamiltonian V = r.gamma V * a.storeEnergy V)
    (hrest : a.momentum 0 = 0) (V : ℝ) (hV : |V| < r.c) :
    a.g V = Real.sqrt (1 - V ^ 2 / r.c ^ 2) := by
  have hc := r.hc
  -- the ODE `g − V g′ = γ`
  have hode : ∀ W, |W| < r.c → a.g W - W * a.g' W = r.gamma W := by
    intro W hW
    have h1 := (a.momentum_hamiltonian W hW).2
    have h2 := hP06 W hW
    rw [h1] at h2
    exact mul_right_cancel₀ (hocc W hW) h2
  -- `g′(0) = 0`
  have h0 : a.g' 0 = 0 := by
    have hc0 : |(0:ℝ)| < r.c := by simpa using hc
    unfold CarriedAction.momentum at hrest
    rcases mul_eq_zero.1 hrest with h | h
    · linarith
    · exact absurd h (hocc 0 hc0)
  -- the particular solution `g₀ = √(1 − V²/c²)`
  set g₀ : ℝ → ℝ := fun W => Real.sqrt (1 - W ^ 2 / r.c ^ 2) with hg₀
  have hpos : ∀ W, |W| < r.c → 0 < 1 - W ^ 2 / r.c ^ 2 := by
    intro W hW
    have : W ^ 2 < r.c ^ 2 := by
      have := sq_lt_sq' (by linarith [neg_abs_le W]) (lt_of_le_of_lt (le_abs_self W) hW)
      simpa using this
    rw [sub_pos, div_lt_one (by positivity)]; exact this
  have hg₀d : ∀ W, |W| < r.c → HasDerivAt g₀ (-(W / r.c ^ 2) / g₀ W) W := by
    intro W hW
    have hin : HasDerivAt (fun W => 1 - W ^ 2 / r.c ^ 2) (-(2 * W / r.c ^ 2)) W := by
      have := ((hasDerivAt_pow 2 W).div_const (r.c ^ 2)).const_sub 1
      convert this using 1; push_cast; ring
    have := hin.sqrt (hpos W hW).ne'
    convert this using 1
    simp only [hg₀]; field_simp
  have hg₀ode : ∀ W, |W| < r.c → g₀ W - W * (-(W / r.c ^ 2) / g₀ W) = r.gamma W := by
    intro W hW
    have hsq : g₀ W ^ 2 = 1 - W ^ 2 / r.c ^ 2 := Real.sq_sqrt (hpos W hW).le
    have hgp : 0 < g₀ W := Real.sqrt_pos.2 (hpos W hW)
    have hsq' : g₀ W ^ 2 * r.c ^ 2 = r.c ^ 2 - W ^ 2 := by
      rw [hsq]; field_simp
    unfold MX05Clock.gamma
    rw [show Real.sqrt (1 - W ^ 2 / r.c ^ 2) = g₀ W from rfl]
    field_simp
    linarith [hsq']
  -- the difference `h = g − g₀` obeys `h = V h′` and `h′(0) = 0`
  set h : ℝ → ℝ := fun W => a.g W - g₀ W with hh
  have hhd : ∀ W, |W| < r.c → HasDerivAt h (a.g' W - (-(W / r.c ^ 2) / g₀ W)) W :=
    fun W hW => (a.hg W hW).sub (hg₀d W hW)
  have hhode : ∀ W, |W| < r.c → h W = W * (a.g' W - (-(W / r.c ^ 2) / g₀ W)) := by
    intro W hW
    have := hode W hW; have := hg₀ode W hW
    simp only [hh]; linarith
  have hh0 : h 0 = 0 := by
    have hc0 : |(0:ℝ)| < r.c := by simpa using hc
    rw [hhode 0 hc0]; ring
  have hh'0 : a.g' 0 - (-((0:ℝ) / r.c ^ 2) / g₀ 0) = 0 := by rw [h0]; simp
  -- on each half-interval `h/W` is constant, and its limit at `0` is `h′(0) = 0`
  have key : ∀ W, |W| < r.c → h W = 0 := by
    intro W hW
    rcases lt_trichotomy W 0 with hneg | hz | hposW
    · -- negative side
      set q : ℝ → ℝ := fun s => h s / s
      have hq : ∀ s ∈ Ioo (-r.c) 0, HasDerivAt q 0 s := by
        intro s hs
        have hs' : |s| < r.c := by rw [abs_lt]; exact ⟨hs.1, by linarith [hs.2]⟩
        have hsne : s ≠ 0 := hs.2.ne
        have := (hhd s hs').div (hasDerivAt_id s) hsne
        convert this using 1
        · rfl
        · have e := hhode s hs'
          simp only [id]
          rw [e]
          ring
      -- q is constant on (-c, 0): compare W with points s → 0⁻
      have hconst : ∀ s ∈ Ioo (-r.c) 0, q s = q W := by
        intro s hs
        have hW' : W ∈ Ioo (-r.c) 0 := ⟨by rw [abs_lt] at hW; linarith [hW.1], hneg⟩
        have hconv : Convex ℝ (Ioo (-r.c) (0:ℝ)) := convex_Ioo _ _
        exact hconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
          (fun x hx => (hq x hx).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hx)
              (hq x hx).differentiableAt, (hq x hx).hasFDerivAt.fderiv]
            ext; simp) hs hW'
      -- the slope at 0 from the left tends to h′(0) = 0
      have hslope : Tendsto (fun s => h s / s) (𝓝[<] 0) (𝓝 0) := by
        have := ((hhd 0 (by simpa using hc)).tendsto_slope_zero_left)
        rw [hh'0] at this
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [zero_add, hh0, sub_zero, smul_eq_mul]
        ring
      have hev : (fun s => h s / s) =ᶠ[𝓝[<] 0] fun _ => q W := by
        have hmem : Ioo (-r.c) (0:ℝ) ∈ 𝓝[<] (0:ℝ) := Ioo_mem_nhdsLT (by linarith)
        filter_upwards [hmem] with s hs using hconst s hs
      have hlim : q W = 0 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hslope
      simp only [q] at hlim
      rcases div_eq_zero_iff.1 hlim with h1 | h1
      · exact h1
      · exact absurd h1 hneg.ne
    · rw [hz]; exact hh0
    · -- positive side
      set q : ℝ → ℝ := fun s => h s / s
      have hq : ∀ s ∈ Ioo 0 r.c, HasDerivAt q 0 s := by
        intro s hs
        have hs' : |s| < r.c := by rw [abs_lt]; exact ⟨by linarith [hs.1], hs.2⟩
        have hsne : s ≠ 0 := hs.1.ne'
        have := (hhd s hs').div (hasDerivAt_id s) hsne
        convert this using 1
        · rfl
        · have e := hhode s hs'
          simp only [id]
          rw [e]
          ring
      have hconst : ∀ s ∈ Ioo 0 r.c, q s = q W := by
        intro s hs
        have hW' : W ∈ Ioo 0 r.c := ⟨hposW, by rw [abs_lt] at hW; exact hW.2⟩
        have hconv : Convex ℝ (Ioo (0:ℝ) r.c) := convex_Ioo _ _
        exact hconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
          (fun x hx => (hq x hx).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hx)
              (hq x hx).differentiableAt, (hq x hx).hasFDerivAt.fderiv]
            ext; simp) hs hW'
      have hslope : Tendsto (fun s => h s / s) (𝓝[>] 0) (𝓝 0) := by
        have := ((hhd 0 (by simpa using hc)).tendsto_slope_zero_right)
        rw [hh'0] at this
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [zero_add, hh0, sub_zero, smul_eq_mul]
        ring
      have hev : (fun s => h s / s) =ᶠ[𝓝[>] 0] fun _ => q W := by
        have hmem : Ioo (0:ℝ) r.c ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT hc
        filter_upwards [hmem] with s hs using hconst s hs
      have hlim : q W = 0 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hslope
      simp only [q] at hlim
      rcases div_eq_zero_iff.1 hlim with h1 | h1
      · exact h1
      · exact absurd h1 hposW.ne'
  have := key V hV
  simp only [hh] at this
  linarith

/-- A registered timelike flight (F499-503): external speed `0 < V < c`, baseline `ℓ`, whole rest
energy `E_* > 0`, laboratory energy `H = γE_*`, momentum `p = VH/c²`, and the carried clock
`g = √(1 − V²/c²)` of `carried_flavour_clock`, so that the elapsed own time over the flight is
`τ_F = g ℓ/V`. -/
structure RegisteredTimelikeFlight where
  c : ℝ
  V : ℝ
  baseline : ℝ
  restEnergy : ℝ
  hc : 0 < c
  hV0 : 0 < V
  hVc : V < c
  hE : 0 < restEnergy

namespace RegisteredTimelikeFlight

variable (r : RegisteredTimelikeFlight)

noncomputable def gamma : ℝ := 1 / Real.sqrt (1 - r.V ^ 2 / r.c ^ 2)
noncomputable def energy : ℝ := r.gamma * r.restEnergy
noncomputable def momentum : ℝ := r.V * r.energy / r.c ^ 2
noncomputable def ownTime : ℝ := Real.sqrt (1 - r.V ^ 2 / r.c ^ 2) * r.baseline / r.V

/-- The beat phase `ΔΦ = dΩ τ_F` accumulated over the flight. -/
noncomputable def beatPhase (Ω : ℝ) (d : ℕ+) : ℝ := (d:ℝ) * Ω * r.ownTime

lemma inner_pos : 0 < 1 - r.V ^ 2 / r.c ^ 2 := by
  have : r.V ^ 2 < r.c ^ 2 := by nlinarith [r.hV0, r.hVc]
  rw [sub_pos, div_lt_one (by nlinarith [r.hc])]; exact this

end RegisteredTimelikeFlight

/-- `F.CLOCK`, F499-503; D2 `flight_phase`: on the carried-clock branch,
`ΔΦ = dΩ ℓ E_*/(VH) = dΩ ℓ E_*/(c² p)`. -/
theorem flight_phase (r : RegisteredTimelikeFlight) (Ω : ℝ) (d : ℕ+) :
    r.beatPhase Ω d = (d:ℝ) * Ω * r.baseline * r.restEnergy / (r.V * r.energy) ∧
      r.beatPhase Ω d = (d:ℝ) * Ω * r.baseline * r.restEnergy / (r.c ^ 2 * r.momentum) := by
  have hin := r.inner_pos
  have hs : 0 < Real.sqrt (1 - r.V ^ 2 / r.c ^ 2) := Real.sqrt_pos.2 hin
  have hV := r.hV0
  have hE := r.hE
  have hc := r.hc
  unfold RegisteredTimelikeFlight.beatPhase RegisteredTimelikeFlight.ownTime
    RegisteredTimelikeFlight.momentum RegisteredTimelikeFlight.energy
    RegisteredTimelikeFlight.gamma
  constructor <;> field_simp

/-- F505-507: at fixed `H, V`, consecutive like extrema in `ℓ` (`ΔΦ` changing by `2π` over `Δℓ`)
give `d E_* Ω = 2π V H/Δℓ` exactly. -/
theorem flight_inverse (r : RegisteredTimelikeFlight) (Ω Δℓ : ℝ) (d : ℕ+) (hΔ : Δℓ ≠ 0)
    (h : (d:ℝ) * Ω * (r.baseline + Δℓ) * r.restEnergy / (r.V * r.energy) -
      (d:ℝ) * Ω * r.baseline * r.restEnergy / (r.V * r.energy) = 2 * π) :
    (d:ℝ) * r.restEnergy * Ω = 2 * π * r.V * r.energy / Δℓ := by
  have hin := r.inner_pos
  have hs : 0 < Real.sqrt (1 - r.V ^ 2 / r.c ^ 2) := Real.sqrt_pos.2 hin
  have hV := r.hV0
  have hE := r.hE
  have hen : 0 < r.energy := by
    unfold RegisteredTimelikeFlight.energy RegisteredTimelikeFlight.gamma; positivity
  rw [eq_div_iff hΔ]
  field_simp at h
  linarith

/-- F504: the high-speed form.  With `V = c √(1 − E_*²/H²)` the phase is the leading term
`dΩE_*ℓ/(cH)` times `(1 − E_*²/H²)^{−1/2}`. -/
theorem flight_high_speed (r : RegisteredTimelikeFlight) (Ω : ℝ) (d : ℕ+) :
    r.V = r.c * Real.sqrt (1 - r.restEnergy ^ 2 / r.energy ^ 2) ∧
      r.beatPhase Ω d = (d:ℝ) * Ω * r.restEnergy * r.baseline / (r.c * r.energy) *
        (1 / Real.sqrt (1 - r.restEnergy ^ 2 / r.energy ^ 2)) := by
  have hin := r.inner_pos
  have hs : 0 < Real.sqrt (1 - r.V ^ 2 / r.c ^ 2) := Real.sqrt_pos.2 hin
  have hV := r.hV0
  have hE := r.hE
  have hc := r.hc
  have hratio : r.restEnergy ^ 2 / r.energy ^ 2 = 1 - r.V ^ 2 / r.c ^ 2 := by
    have hsq := Real.sq_sqrt hin.le
    unfold RegisteredTimelikeFlight.energy RegisteredTimelikeFlight.gamma
    rw [mul_pow, div_pow, one_pow, hsq]
    field_simp
  have hV' : r.V = r.c * Real.sqrt (1 - r.restEnergy ^ 2 / r.energy ^ 2) := by
    rw [hratio, show 1 - (1 - r.V ^ 2 / r.c ^ 2) = (r.V / r.c) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    field_simp
  refine ⟨hV', ?_⟩
  have hen : 0 < r.energy := by
    unfold RegisteredTimelikeFlight.energy RegisteredTimelikeFlight.gamma; positivity
  have h1 := (flight_phase r Ω d).1
  rw [h1]
  have hsq : 0 < Real.sqrt (1 - r.restEnergy ^ 2 / r.energy ^ 2) := by
    rw [hratio, show 1 - (1 - r.V ^ 2 / r.c ^ 2) = (r.V / r.c) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    positivity
  conv_lhs => rw [hV']
  field_simp

/-! ## The zero reversal rate of a sharp electric tuple (F562-564) -/

/-- F564: "In free motion `J̇_j = det(P_j/μ, P_j) + det(X_j, −μΩ_j²X_j) = 0`. A common planar
rotation of `X_j, P_j` also preserves their determinant."  Along a free or uniformly rotated
history the circulation `J = det(X, P)` has zero rate, so its sign does not change. -/
theorem zero_reversal_rate (μ Ω : ℝ) (hμ : μ ≠ 0) {X₁ X₂ P₁ P₂ : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt X₁ (P₁ t / μ) t) (h2 : ∀ t, HasDerivAt X₂ (P₂ t / μ) t)
    (h3 : ∀ t, HasDerivAt P₁ (-μ * Ω ^ 2 * X₁ t) t) (h4 : ∀ t, HasDerivAt P₂ (-μ * Ω ^ 2 * X₂ t) t)
    (t : ℝ) :
    HasDerivAt (fun t => X₁ t * P₂ t - X₂ t * P₁ t) 0 t ∧
      ∀ ψ : ℝ, (Real.cos ψ * X₁ t - Real.sin ψ * X₂ t) * (Real.sin ψ * P₁ t + Real.cos ψ * P₂ t) -
        (Real.sin ψ * X₁ t + Real.cos ψ * X₂ t) * (Real.cos ψ * P₁ t - Real.sin ψ * P₂ t) =
        X₁ t * P₂ t - X₂ t * P₁ t := by
  refine ⟨?_, fun ψ => ?_⟩
  · have := ((h1 t).mul (h4 t)).sub ((h2 t).mul (h3 t))
    convert this using 1
    field_simp; ring
  · have := Real.sin_sq_add_cos_sq ψ
    linear_combination (X₁ t * P₂ t - X₂ t * P₁ t) * this

/-! ## The coupled two-mode fixture (F828, MX §12) -/

lemma hasDerivAt_mul_left (k x : ℝ) : HasDerivAt (fun x => k * x) k x := by
  simpa using (hasDerivAt_id x).const_mul k

/-- A twice-differentiable solution of `y'' = −k² y`, `k > 0`, is
`y(0) cos kx + (y′(0)/k) sin kx`, with the matching derivative. -/
theorem harmonic_classification {y y' : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (-k ^ 2 * y x) x) (x : ℝ) :
    y x = y 0 * Real.cos (k * x) + y' 0 / k * Real.sin (k * x) ∧
      y' x = -(y 0 * k) * Real.sin (k * x) + y' 0 * Real.cos (k * x) := by
  have hk0 : k ≠ 0 := hk.ne'
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → ℝ, Y = fun x => y 0 * Real.cos (k * x) +
      y' 0 / k * Real.sin (k * x) := ⟨_, rfl⟩
  obtain ⟨Y', hY'def⟩ : ∃ Y' : ℝ → ℝ, Y' = fun x => -(y 0 * k) * Real.sin (k * x) +
      y' 0 * Real.cos (k * x) := ⟨_, rfl⟩
  have hY : ∀ x, HasDerivAt Y (Y' x) x := by
    intro x
    have h1 := ((hasDerivAt_mul_left k x).cos).const_mul (y 0)
    have h2 := ((hasDerivAt_mul_left k x).sin).const_mul (y' 0 / k)
    rw [hYdef, hY'def]
    convert h1.add h2 using 1
    field_simp
  have hY' : ∀ x, HasDerivAt Y' (-k ^ 2 * Y x) x := by
    intro x
    have h1 := ((hasDerivAt_mul_left k x).sin).const_mul (-(y 0 * k))
    have h2 := ((hasDerivAt_mul_left k x).cos).const_mul (y' 0)
    rw [hYdef, hY'def]
    convert h1.add h2 using 1
    field_simp
    ring
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun x => (y' x - Y' x) ^ 2 + k ^ 2 * (y x - Y x) ^ 2 :=
    ⟨_, rfl⟩
  have hEd : ∀ x, HasDerivAt E 0 x := by
    intro x
    have h1 := ((hy' x).sub (hY' x)).pow 2
    have h2 := (((hy x).sub (hY x)).pow 2).const_mul (k ^ 2)
    rw [hE]
    convert h1.add h2 using 1
    simp only [Pi.sub_apply]; push_cast; ring
  have hE0 : E 0 = 0 := by rw [hE, hYdef, hY'def]; simp
  have hzero : ∀ x, y x = Y x ∧ y' x = Y' x := by
    intro x
    have hEx : E x = 0 := by
      rw [is_const_of_deriv_eq_zero (fun x => (hEd x).differentiableAt)
        (fun x => (hEd x).deriv) x 0, hE0]
    rw [hE] at hEx
    simp only at hEx
    have h3 : 0 ≤ k ^ 2 * (y x - Y x) ^ 2 := by positivity
    have h4 : 0 ≤ (y' x - Y' x) ^ 2 := sq_nonneg _
    have a1 : (y' x - Y' x) ^ 2 = 0 := by linarith
    have a2 : k ^ 2 * (y x - Y x) ^ 2 = 0 := by linarith
    have a3 : (y x - Y x) ^ 2 = 0 := by
      rcases mul_eq_zero.1 a2 with h | h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hk0
      · exact h
    constructor
    · linarith [pow_eq_zero_iff two_ne_zero |>.1 a3]
    · linarith [pow_eq_zero_iff two_ne_zero |>.1 a1]
  obtain ⟨hx1, hx2⟩ := hzero x
  rw [hx1, hx2, hYdef, hY'def]
  exact ⟨rfl, rfl⟩

/-- F828 (MX §12): for the static coupling with diagonal restoring entries `5/2` and
off-diagonal entries `3/2`, identical for both value-plane directions, every solution interchanges
the two modal states at `t = π`, and the total circulation `Σ_n J_n` is conserved at every time. -/
theorem two_mode_exchange {x₁ x₂ v₁ v₂ : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt x₁ (v₁ t) t) (h2 : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (h3 : ∀ t, HasDerivAt v₁ (-(5 / 2) * x₁ t - 3 / 2 * x₂ t) t)
    (h4 : ∀ t, HasDerivAt v₂ (-(3 / 2) * x₁ t - 5 / 2 * x₂ t) t) :
    x₁ π = x₂ 0 ∧ v₁ π = v₂ 0 ∧ x₂ π = x₁ 0 ∧ v₂ π = v₁ 0 := by
  -- the sum and difference decouple
  have hS : ∀ t, HasDerivAt (fun t => x₁ t + x₂ t) (v₁ t + v₂ t) t := fun t => (h1 t).add (h2 t)
  have hS' : ∀ t, HasDerivAt (fun t => v₁ t + v₂ t) (-(2:ℝ) ^ 2 * (x₁ t + x₂ t)) t := fun t => by
    convert (h3 t).add (h4 t) using 1; ring
  have hD : ∀ t, HasDerivAt (fun t => x₁ t - x₂ t) (v₁ t - v₂ t) t := fun t => (h1 t).sub (h2 t)
  have hD' : ∀ t, HasDerivAt (fun t => v₁ t - v₂ t) (-(1:ℝ) ^ 2 * (x₁ t - x₂ t)) t := fun t => by
    convert (h3 t).sub (h4 t) using 1; ring
  obtain ⟨s1, s2⟩ := harmonic_classification (by norm_num : (0:ℝ) < 2) hS hS' π
  obtain ⟨d1, d2⟩ := harmonic_classification (by norm_num : (0:ℝ) < 1) hD hD' π
  have c2 : Real.cos (2 * π) = 1 := Real.cos_two_pi
  have s2π : Real.sin (2 * π) = 0 := Real.sin_two_pi
  simp only [c2, s2π, one_mul, Real.cos_pi, Real.sin_pi, mul_zero, add_zero, mul_one,
    mul_neg] at s1 s2 d1 d2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- F828: along any solution of the coupled fixture, with the coupling acting identically on both
value-plane components, `d/dt (J₁ + J₂) = 0` for `J_n = ε(X_n, Ẋ_n)`. -/
theorem two_mode_circulation_conserved {X₁a X₁b X₂a X₂b V₁a V₁b V₂a V₂b : ℝ → ℝ}
    (h1a : ∀ t, HasDerivAt X₁a (V₁a t) t) (h1b : ∀ t, HasDerivAt X₁b (V₁b t) t)
    (h2a : ∀ t, HasDerivAt X₂a (V₂a t) t) (h2b : ∀ t, HasDerivAt X₂b (V₂b t) t)
    (k1a : ∀ t, HasDerivAt V₁a (-(5 / 2) * X₁a t - 3 / 2 * X₂a t) t)
    (k1b : ∀ t, HasDerivAt V₁b (-(5 / 2) * X₁b t - 3 / 2 * X₂b t) t)
    (k2a : ∀ t, HasDerivAt V₂a (-(3 / 2) * X₁a t - 5 / 2 * X₂a t) t)
    (k2b : ∀ t, HasDerivAt V₂b (-(3 / 2) * X₁b t - 5 / 2 * X₂b t) t) (t : ℝ) :
    HasDerivAt (fun t => (X₁a t * V₁b t - X₁b t * V₁a t) + (X₂a t * V₂b t - X₂b t * V₂a t)) 0 t := by
  have := ((((h1a t).mul (k1b t)).sub ((h1b t).mul (k1a t))).add
    (((h2a t).mul (k2b t)).sub ((h2b t).mul (k2a t))))
  convert this using 1
  ring

end Patterns.Analysis.Flavour

/-! ## Axiom audit -/

#print axioms Patterns.Analysis.Flavour.flavour_period_iff
#print axioms Patterns.Analysis.Flavour.shortest_return
#print axioms Patterns.Analysis.Flavour.pure_wave_energy
#print axioms Patterns.Analysis.Flavour.two_line_witness
#print axioms Patterns.Analysis.Flavour.balanced_products
#print axioms Patterns.Analysis.Flavour.two_line_fringe
#print axioms Patterns.Analysis.Flavour.single_line_constant
#print axioms Patterns.Analysis.Flavour.registered_neutral_copy
#print axioms Patterns.Analysis.Flavour.phase_witness_constant
#print axioms Patterns.Analysis.Flavour.reflection_sign
#print axioms Patterns.Analysis.Flavour.reflection_reverses_witness
#print axioms Patterns.Analysis.Flavour.CarriedAction.momentum_hamiltonian
#print axioms Patterns.Analysis.Flavour.carried_flavour_clock
#print axioms Patterns.Analysis.Flavour.flight_phase
#print axioms Patterns.Analysis.Flavour.flight_inverse
#print axioms Patterns.Analysis.Flavour.flight_high_speed
#print axioms Patterns.Analysis.Flavour.zero_reversal_rate
#print axioms Patterns.Analysis.Flavour.harmonic_classification
#print axioms Patterns.Analysis.Flavour.two_mode_exchange
#print axioms Patterns.Analysis.Flavour.two_mode_circulation_conserved
