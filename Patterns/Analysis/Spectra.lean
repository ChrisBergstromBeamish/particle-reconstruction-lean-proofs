import Mathlib

/-!
# Patterns.Analysis.Spectra (agent B, LEAN-2B)

Spectra of the spatial operators of the interval and loop spaces, and the mode integrals that the
source documents use.

Contract claims (LEAN-1, B5): `Q.SPECT` (Q254-260), `F.WAVE` (F423-428), `I.WAVE` (I311-312),
`G` receiver profiles (G369), `E.VAR` profiles and overlap (E281, E316-317), `C.SPECT` (C331),
`Q.MOM` cosine moment (Q337-341), `T.CONNECT` adjacent flavour multiplication (T290-292).

These are statements of mathematics on the carriers of contract B3.  The physical premises that
select each carrier (Q0, F0, I0, G0, E0, C0; L2 UNTRACED) are not used inside the proofs: a
spectral statement holds for the carrier whatever selects it.  The eigenfunctions are taken as
twice-differentiable functions on all of `ℝ` (recorded as a difference in the report).
-/

namespace Patterns.Analysis.Spectra

open Real Set Filter Topology

/-! ## Solutions of `y'' = -k² y` -/

lemma hasDerivAt_mul_left (k x : ℝ) : HasDerivAt (fun x => k * x) k x := by
  simpa using (hasDerivAt_id x).const_mul k

/-- A twice-differentiable solution of `y'' = -k² y` with `k > 0` is
`y(0) cos kx + (y'(0)/k) sin kx`. -/
theorem harmonic_classification {y y' : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (-k ^ 2 * y x) x) (x : ℝ) :
    y x = y 0 * cos (k * x) + y' 0 / k * sin (k * x) := by
  have hk0 : k ≠ 0 := hk.ne'
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → ℝ, Y = fun x => y 0 * cos (k * x) + y' 0 / k * sin (k * x) :=
    ⟨_, rfl⟩
  obtain ⟨Y', hY'def⟩ : ∃ Y' : ℝ → ℝ, Y' = fun x => -(y 0 * k) * sin (k * x) + y' 0 * cos (k * x) :=
    ⟨_, rfl⟩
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
  have hE0 : E 0 = 0 := by
    rw [hE, hYdef, hY'def]; simp
  have hEx : E x = 0 := by
    have := is_const_of_deriv_eq_zero (fun x => (hEd x).differentiableAt)
      (fun x => (hEd x).deriv) x 0
    rw [this, hE0]
  rw [hE] at hEx
  have h1 : 0 ≤ (y' x - Y' x) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ k ^ 2 * (y x - Y x) ^ 2 := by positivity
  have h4 : k ^ 2 * (y x - Y x) ^ 2 = 0 := by simp only at hEx; linarith
  have hsq : (y x - Y x) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hk0
    · exact h
  have : y x - Y x = 0 := pow_eq_zero_iff two_ne_zero |>.1 hsq
  have hYx : Y x = y 0 * cos (k * x) + y' 0 / k * sin (k * x) := by rw [hYdef]
  linarith

/-- The derivative of the classified solution. -/
lemma harmonic_deriv {y y' : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (-k ^ 2 * y x) x) (x : ℝ) :
    y' x = -(y 0 * k) * sin (k * x) + y' 0 * cos (k * x) := by
  have hform : y = fun x => y 0 * cos (k * x) + y' 0 / k * sin (k * x) :=
    funext (harmonic_classification hk hy hy')
  have h1 := ((hasDerivAt_mul_left k x).cos).const_mul (y 0)
  have h2 := ((hasDerivAt_mul_left k x).sin).const_mul (y' 0 / k)
  have h3 := h1.add h2
  have h4 := hy x
  rw [hform] at h4
  rw [h4.unique h3]
  field_simp

/-! ## Elementary integral facts -/

/-- A continuous function, nonnegative on `[a, b]`, with zero integral over `[a, b]`, vanishes on
`[a, b]`. -/
lemma eq_zero_of_integral_eq_zero {G : ℝ → ℝ} (hG : Continuous G) {a b : ℝ} (hab : a < b)
    (hnn : ∀ x ∈ Icc a b, 0 ≤ G x) (hI : ∫ x in a..b, G x = 0) : ∀ x ∈ Icc a b, G x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < G x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  have hev : ∀ᶠ y in 𝓝 x, 0 < G y := (hG.tendsto x).eventually (lt_mem_nhds hpos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hpq : max a (x - r / 2) < min b (x + r / 2) := by
    simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hap : a ≤ max a (x - r / 2) := le_max_left _ _
  have hqb : min b (x + r / 2) ≤ b := min_le_left _ _
  have h1 : (∫ y in a..max a (x - r / 2), G y) + (∫ y in max a (x - r / 2)..min b (x + r / 2), G y)
      + (∫ y in min b (x + r / 2)..b, G y) = ∫ y in a..b, G y := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ _)
        (hG.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ _)
        (hG.intervalIntegrable _ _)]
  have h2 : 0 ≤ ∫ y in a..max a (x - r / 2), G y := intervalIntegral.integral_nonneg hap
    (fun y hy => hnn y ⟨hy.1, by linarith [hy.2]⟩)
  have h3 : 0 < ∫ y in max a (x - r / 2)..min b (x + r / 2), G y := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hG.intervalIntegrable _ _) _ hpq
    intro y hy
    apply hball
    rw [Real.dist_eq, abs_lt]
    have e1 : x - r / 2 ≤ max a (x - r / 2) := le_max_right _ _
    have e2 : min b (x + r / 2) ≤ x + r / 2 := min_le_right _ _
    constructor <;> linarith [hy.1, hy.2]
  have h4 : 0 ≤ ∫ y in min b (x + r / 2)..b, G y := intervalIntegral.integral_nonneg hqb
    (fun y hy => hnn y ⟨by linarith [hy.1], hy.2⟩)
  linarith

/-- A function with zero derivative on `[a, b]` is constant there. -/
lemma const_of_deriv_zero_on {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : ∀ x ∈ Icc a b, f' x = 0) : ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [h]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
  rw [h0 c ⟨hc.1.le, by linarith [hc.2, hx.2]⟩] at hslope
  have hne : x - a ≠ 0 := by linarith
  have : f x - f a = 0 := by
    rw [eq_div_iff hne] at hslope; linarith
  linarith

/-- `λ ∫ₐᵇ X² = ∫ₐᵇ X′²` for a solution of `X'' = -λ X` whose boundary product `X X′` takes equal
values at the two ends ("multiplication by X and integration", F423, G369). -/
lemma eigen_integral_identity {X X' : ℝ → ℝ} {lam a b : ℝ} (hX : ∀ x, HasDerivAt X (X' x) x)
    (hX' : ∀ x, HasDerivAt X' (-lam * X x) x) (hbd : X b * X' b = X a * X' a) :
    lam * ∫ x in a..b, X x ^ 2 = ∫ x in a..b, X' x ^ 2 := by
  have cX : Continuous X := continuous_iff_continuousAt.2 fun x => (hX x).continuousAt
  have cX' : Continuous X' := continuous_iff_continuousAt.2 fun x => (hX' x).continuousAt
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (u := X)
    (v := X') (u' := X') (v' := fun x => -lam * X x) (fun x _ => hX x) (fun x _ => hX' x)
    (cX'.intervalIntegrable _ _) ((continuous_const.mul cX).intervalIntegrable _ _)
  rw [hbd, sub_self, zero_sub] at ibp
  have e1 : ∫ x in a..b, X x * (-lam * X x) = -(lam * ∫ x in a..b, X x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; funext x; ring
  have e2 : ∫ x in a..b, X' x * X' x = ∫ x in a..b, X' x ^ 2 := by
    congr 1; funext x; ring
  rw [e1, e2] at ibp
  linarith

/-- On `[a, b]` with `a < b`, a solution of `X'' = -λ X` with `λ ≤ 0` and equal boundary products
has `X′ = 0` on `[a, b]`. -/
lemma deriv_zero_of_nonpos {X X' : ℝ → ℝ} {lam a b : ℝ} (hab : a < b)
    (hX : ∀ x, HasDerivAt X (X' x) x) (hX' : ∀ x, HasDerivAt X' (-lam * X x) x)
    (hbd : X b * X' b = X a * X' a) (hlam : lam ≤ 0) : ∀ x ∈ Icc a b, X' x = 0 := by
  have cX' : Continuous X' := continuous_iff_continuousAt.2 fun x => (hX' x).continuousAt
  have hid := eigen_integral_identity hX hX' hbd
  have hX2 : 0 ≤ ∫ x in a..b, X x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun x _ => sq_nonneg _)
  have hX'2 : 0 ≤ ∫ x in a..b, X' x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun x _ => sq_nonneg _)
  have hzero : ∫ x in a..b, X' x ^ 2 = 0 := by nlinarith
  have := eq_zero_of_integral_eq_zero (cX'.pow 2) hab (fun x _ => sq_nonneg _) hzero
  intro x hx
  exact pow_eq_zero_iff two_ne_zero |>.1 (this x hx)

/-! ## The fixed-end interval: `Q.SPECT` (Q254) and `F.WAVE` (F423) -/

/-- `Q.SPECT`, Q254, and `F.WAVE`, F423: a nonzero twice-differentiable solution of `-X'' = λ X`
vanishing at `0` and `L > 0` has `λ = (nπ/L)²` for a positive integer `n` and is a multiple of
`sin(nπξ/L)`. -/
theorem dirichlet_spectrum {X X' : ℝ → ℝ} {lam L : ℝ} (hL : 0 < L)
    (hX : ∀ x, HasDerivAt X (X' x) x) (hX' : ∀ x, HasDerivAt X' (-lam * X x) x)
    (h0 : X 0 = 0) (hL0 : X L = 0) (hne : ∃ x ∈ Icc 0 L, X x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ lam = (n * π / L) ^ 2 ∧
      ∀ x, X x = X' 0 / (n * π / L) * sin (n * π / L * x) := by
  by_cases hlam : 0 < lam
  · have hk : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
    have hk2 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    have hX'k : ∀ x, HasDerivAt X' (-(Real.sqrt lam) ^ 2 * X x) x := fun x => by
      rw [hk2]; exact hX' x
    have hform := harmonic_classification hk hX hX'k
    simp only [h0, zero_mul, zero_add] at hform
    have hX'0 : X' 0 ≠ 0 := by
      intro h
      obtain ⟨x, _, hx⟩ := hne
      apply hx; rw [hform x, h]; simp
    have hs : sin (Real.sqrt lam * L) = 0 := by
      have := hform L
      rw [hL0] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact absurd ((div_eq_zero_iff).1 h |>.resolve_right hk.ne') hX'0
      · exact h
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hs
    have hmpos : (0:ℝ) < m := by
      have h1 : 0 < Real.sqrt lam * L := mul_pos hk hL
      by_contra hle
      have : (m:ℝ) * π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) Real.pi_pos.le
      linarith
    have hm1 : (0:ℤ) < m := by exact_mod_cast hmpos
    have hmn : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm1.le
    have hkv : Real.sqrt lam = m * π / L := by
      rw [eq_div_iff hL.ne']; linarith
    refine ⟨m.toNat, by omega, ?_, ?_⟩
    · rw [hmn, ← hkv, hk2]
    · intro x; rw [hform x, hmn, ← hkv]
  · exfalso
    have hd := deriv_zero_of_nonpos hL hX hX' (by rw [h0, hL0]; ring) (not_lt.1 hlam)
    have hc := const_of_deriv_zero_on hX hd
    obtain ⟨x, hx, hxne⟩ := hne
    exact hxne (by rw [hc x hx, h0])

/-! ## The periodic mean-zero loop: `I.WAVE` (I311), G369, E281 -/

lemma deriv_periodic {φ φ' : ℝ → ℝ} {P : ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hper : ∀ x, φ (x + P) = φ x) (x : ℝ) : φ' (x + P) = φ' x := by
  have h1 : HasDerivAt (fun y => φ (y + P)) (φ' (x + P)) x := (hφ (x + P)).comp_add_const x P
  have h2 : (fun y => φ (y + P)) = φ := funext hper
  rw [h2] at h1
  exact h1.unique (hφ x)

lemma deriv_antiperiodic {φ φ' : ℝ → ℝ} {P : ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hper : ∀ x, φ (x + P) = -φ x) (x : ℝ) : φ' (x + P) = -φ' x := by
  have h1 : HasDerivAt (fun y => φ (y + P)) (φ' (x + P)) x := (hφ (x + P)).comp_add_const x P
  have h2 : (fun y => φ (y + P)) = fun y => -φ y := funext hper
  rw [h2] at h1
  exact h1.unique (hφ x).neg

/-- `I.WAVE`, I311; G369; E281: a nonzero twice-differentiable `2π`-periodic solution of
`-φ'' = λ φ` with zero mean over the loop has `λ = n²` for a positive integer `n`, and is
`φ(0) cos nθ + (φ′(0)/n) sin nθ`. -/
theorem periodic_spectrum {φ φ' : ℝ → ℝ} {lam : ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : ∀ x, HasDerivAt φ' (-lam * φ x) x)
    (hper : ∀ x, φ (x + 2 * π) = φ x) (hmean : ∫ x in (0:ℝ)..(2 * π), φ x = 0)
    (hne : ∃ x, φ x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ lam = (n:ℝ) ^ 2 ∧
      ∀ x, φ x = φ 0 * cos (n * x) + φ' 0 / n * sin (n * x) := by
  have h2pi : 0 < 2 * π := by positivity
  by_cases hlam : 0 < lam
  · have hk : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
    have hk2 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    have hφ'k : ∀ x, HasDerivAt φ' (-(Real.sqrt lam) ^ 2 * φ x) x := fun x => by
      rw [hk2]; exact hφ' x
    have hform := harmonic_classification hk hφ hφ'k
    have hder := harmonic_deriv hk hφ hφ'k
    have p1 := hper 0
    have p2 := deriv_periodic hφ hper 0
    simp only [zero_add] at p1 p2
    rw [hform (2 * π)] at p1
    rw [hder (2 * π)] at p2
    have hBk : φ' 0 = φ' 0 / Real.sqrt lam * Real.sqrt lam := by field_simp
    have e1 : φ 0 * (cos (Real.sqrt lam * (2 * π)) - 1) +
        φ' 0 / Real.sqrt lam * sin (Real.sqrt lam * (2 * π)) = 0 := by linarith
    have e2 : -(φ 0 * sin (Real.sqrt lam * (2 * π))) +
        φ' 0 / Real.sqrt lam * (cos (Real.sqrt lam * (2 * π)) - 1) = 0 := by
      have h' : Real.sqrt lam * (-(φ 0 * sin (Real.sqrt lam * (2 * π))) +
          φ' 0 / Real.sqrt lam * (cos (Real.sqrt lam * (2 * π)) - 1)) = 0 := by
        have : φ' 0 / Real.sqrt lam * Real.sqrt lam = φ' 0 := by field_simp
        linear_combination p2 + (cos (Real.sqrt lam * (2 * π)) - 1) * this
      rcases mul_eq_zero.1 h' with h | h
      · exact absurd h hk.ne'
      · exact h
    have hpyth := sin_sq_add_cos_sq (Real.sqrt lam * (2 * π))
    have hc1 : cos (Real.sqrt lam * (2 * π)) = 1 := by
      by_contra hc
      have hne2 : (2 - 2 * cos (Real.sqrt lam * (2 * π))) ≠ 0 := by
        intro h; apply hc; linarith
      have hA : φ 0 * (2 - 2 * cos (Real.sqrt lam * (2 * π))) = 0 := by
        linear_combination (cos (Real.sqrt lam * (2 * π)) - 1) * e1 -
          sin (Real.sqrt lam * (2 * π)) * e2 - φ 0 * hpyth
      have hB : φ' 0 / Real.sqrt lam * (2 - 2 * cos (Real.sqrt lam * (2 * π))) = 0 := by
        linear_combination sin (Real.sqrt lam * (2 * π)) * e1 +
          (cos (Real.sqrt lam * (2 * π)) - 1) * e2 - φ' 0 / Real.sqrt lam * hpyth
      have hA0 := (mul_eq_zero.1 hA).resolve_right hne2
      have hB0 := (mul_eq_zero.1 hB).resolve_right hne2
      obtain ⟨x, hx⟩ := hne
      apply hx; rw [hform x, hA0, hB0]; ring
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hc1
    have hkm : Real.sqrt lam = m := (mul_right_cancel₀ h2pi.ne' hm).symm
    have hmpos : (0:ℤ) < m := by
      have : (0:ℝ) < m := hkm ▸ hk
      exact_mod_cast this
    have hmn : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hmpos.le
    refine ⟨m.toNat, by omega, ?_, ?_⟩
    · rw [hmn, ← hkm, hk2]
    · intro x; rw [hform x, hmn, ← hkm]
  · exfalso
    have hbd : φ (2 * π) * φ' (2 * π) = φ 0 * φ' 0 := by
      have p1 := hper 0; have p2 := deriv_periodic hφ hper 0
      simp only [zero_add] at p1 p2; rw [p1, p2]
    have hd := deriv_zero_of_nonpos h2pi hφ hφ' hbd (not_lt.1 hlam)
    have hc := const_of_deriv_zero_on hφ hd
    have hφ0 : φ 0 = 0 := by
      have e : ∫ x in (0:ℝ)..(2 * π), φ x = ∫ x in (0:ℝ)..(2 * π), φ 0 := by
        apply intervalIntegral.integral_congr
        intro x hx; rw [uIcc_of_le h2pi.le] at hx; exact hc x hx
      rw [e, intervalIntegral.integral_const, smul_eq_mul] at hmean
      rcases mul_eq_zero.1 hmean with h | h
      · linarith
      · exact h
    obtain ⟨x, hx⟩ := hne
    have hP : Function.Periodic φ (2 * π) := hper
    obtain ⟨y, hy, hxy⟩ := hP.exists_mem_Ico₀ h2pi x
    apply hx; rw [hxy, hc y ⟨hy.1, hy.2.le⟩, hφ0]

/-! ## The twisted loop: `C.SPECT` (C331) -/

/-- `C.SPECT`, C331: a nonzero twice-differentiable solution of `-φ'' = λ φ` with the twisted
return `φ(θ + 2π) = −φ(θ)` has `λ = (n + ½)²` for a natural number `n`: half-integral
frequencies and no zero mode. -/
theorem twisted_spectrum {φ φ' : ℝ → ℝ} {lam : ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : ∀ x, HasDerivAt φ' (-lam * φ x) x)
    (htw : ∀ x, φ (x + 2 * π) = -φ x) (hne : ∃ x, φ x ≠ 0) :
    ∃ n : ℕ, lam = ((n:ℝ) + 1 / 2) ^ 2 ∧
      ∀ x, φ x = φ 0 * cos (((n:ℝ) + 1 / 2) * x) + φ' 0 / ((n:ℝ) + 1 / 2) *
        sin (((n:ℝ) + 1 / 2) * x) := by
  have h2pi : 0 < 2 * π := by positivity
  by_cases hlam : 0 < lam
  · have hk : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
    have hk2 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    have hφ'k : ∀ x, HasDerivAt φ' (-(Real.sqrt lam) ^ 2 * φ x) x := fun x => by
      rw [hk2]; exact hφ' x
    have hform := harmonic_classification hk hφ hφ'k
    have hder := harmonic_deriv hk hφ hφ'k
    have p1 := htw 0
    have p2 := deriv_antiperiodic hφ htw 0
    simp only [zero_add] at p1 p2
    rw [hform (2 * π)] at p1
    rw [hder (2 * π)] at p2
    have e1 : φ 0 * (cos (Real.sqrt lam * (2 * π)) + 1) +
        φ' 0 / Real.sqrt lam * sin (Real.sqrt lam * (2 * π)) = 0 := by linarith
    have e2 : -(φ 0 * sin (Real.sqrt lam * (2 * π))) +
        φ' 0 / Real.sqrt lam * (cos (Real.sqrt lam * (2 * π)) + 1) = 0 := by
      have h' : Real.sqrt lam * (-(φ 0 * sin (Real.sqrt lam * (2 * π))) +
          φ' 0 / Real.sqrt lam * (cos (Real.sqrt lam * (2 * π)) + 1)) = 0 := by
        have : φ' 0 / Real.sqrt lam * Real.sqrt lam = φ' 0 := by field_simp
        linear_combination p2 + (cos (Real.sqrt lam * (2 * π)) + 1) * this
      rcases mul_eq_zero.1 h' with h | h
      · exact absurd h hk.ne'
      · exact h
    have hpyth := sin_sq_add_cos_sq (Real.sqrt lam * (2 * π))
    have hc1 : cos (Real.sqrt lam * (2 * π)) = -1 := by
      by_contra hc
      have hne2 : (2 + 2 * cos (Real.sqrt lam * (2 * π))) ≠ 0 := by
        intro h; apply hc; linarith
      have hA : φ 0 * (2 + 2 * cos (Real.sqrt lam * (2 * π))) = 0 := by
        linear_combination (cos (Real.sqrt lam * (2 * π)) + 1) * e1 -
          sin (Real.sqrt lam * (2 * π)) * e2 - φ 0 * hpyth
      have hB : φ' 0 / Real.sqrt lam * (2 + 2 * cos (Real.sqrt lam * (2 * π))) = 0 := by
        linear_combination sin (Real.sqrt lam * (2 * π)) * e1 +
          (cos (Real.sqrt lam * (2 * π)) + 1) * e2 - φ' 0 / Real.sqrt lam * hpyth
      have hA0 := (mul_eq_zero.1 hA).resolve_right hne2
      have hB0 := (mul_eq_zero.1 hB).resolve_right hne2
      obtain ⟨x, hx⟩ := hne
      apply hx; rw [hform x, hA0, hB0]; ring
    obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.1 hc1
    have hkm : Real.sqrt lam = m + 1 / 2 := by
      have h' : (Real.sqrt lam - (m + 1 / 2)) * (2 * π) = 0 := by linarith
      have := (mul_eq_zero.1 h').resolve_right h2pi.ne'
      linarith
    have hm0 : (0:ℤ) ≤ m := by
      have h1 : (0:ℝ) < m + 1 / 2 := hkm ▸ hk
      have h2 : (-1:ℝ) < m := by linarith
      have h3 : (-1:ℤ) < m := by exact_mod_cast h2
      omega
    have hmn : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm0
    refine ⟨m.toNat, ?_, ?_⟩
    · rw [hmn, ← hkm, hk2]
    · intro x; rw [hform x, hmn, ← hkm]
  · exfalso
    have hbd : φ (2 * π) * φ' (2 * π) = φ 0 * φ' 0 := by
      have p1 := htw 0; have p2 := deriv_antiperiodic hφ htw 0
      simp only [zero_add] at p1 p2; rw [p1, p2]; ring
    have hd := deriv_zero_of_nonpos h2pi hφ hφ' hbd (not_lt.1 hlam)
    have hc := const_of_deriv_zero_on hφ hd
    have hφ0 : φ 0 = 0 := by
      have h1 := hc (2 * π) ⟨h2pi.le, le_rfl⟩
      have h2 := htw 0
      simp only [zero_add] at h2
      linarith
    have hzero : ∀ y ∈ Icc 0 (2 * π), φ y = 0 := fun y hy => by rw [hc y hy, hφ0]
    obtain ⟨x, hx⟩ := hne
    have hP : Function.Periodic φ (4 * π) := by
      intro y
      rw [show y + 4 * π = (y + 2 * π) + 2 * π by ring, htw, htw, neg_neg]
    obtain ⟨y, hy, hxy⟩ := hP.exists_mem_Ico₀ (by positivity) x
    apply hx; rw [hxy]
    rcases le_or_gt y (2 * π) with hle | hgt
    · exact hzero y ⟨hy.1, hle⟩
    · have := htw (y - 2 * π)
      rw [show y - 2 * π + 2 * π = y by ring] at this
      rw [this, hzero (y - 2 * π) ⟨by linarith, by linarith [hy.2]⟩, neg_zero]

/-! ## Mode integrals -/

/-- `∫₀^π cos(p x) dx` for an integer `p`. -/
lemma integral_cos_int_pi (p : ℤ) :
    ∫ x in (0:ℝ)..π, cos ((p:ℝ) * x) = if p = 0 then π else 0 := by
  split_ifs with hp
  · subst hp; simp
  · have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hp', integral_cos]
    simp [Real.sin_int_mul_pi]

/-- `∫₀^{2π} cos(p x) dx` for an integer `p`. -/
lemma integral_cos_int_two_pi (p : ℤ) :
    ∫ x in (0:ℝ)..(2 * π), cos ((p:ℝ) * x) = if p = 0 then 2 * π else 0 := by
  split_ifs with hp
  · subst hp; simp
  · have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hp', integral_cos]
    have : sin ((p:ℝ) * (2 * π)) = 0 := by
      rw [show (p:ℝ) * (2 * π) = ((2 * p : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi _
    simp [this]

/-- `∫₀^{2π} sin(p x) dx = 0` for an integer `p`. -/
lemma integral_sin_int_two_pi (p : ℤ) : ∫ x in (0:ℝ)..(2 * π), sin ((p:ℝ) * x) = 0 := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp
    rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hp', integral_sin]
    simp [Real.cos_int_mul_two_pi]

/-- `∫₀^{2π} cos(p x − c) dx = 2π cos c · [p = 0]` for an integer `p`. -/
lemma integral_cos_shift_two_pi (p : ℤ) (c : ℝ) :
    ∫ x in (0:ℝ)..(2 * π), cos ((p:ℝ) * x - c) = if p = 0 then 2 * π * cos c else 0 := by
  have e : (fun x => cos ((p:ℝ) * x - c)) =
      fun x => cos c * cos ((p:ℝ) * x) + sin c * sin ((p:ℝ) * x) := by
    funext x; rw [Real.cos_sub]; ring
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_int_two_pi, integral_sin_int_two_pi]
  · split_ifs <;> ring
  · exact (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))
      ).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id))
      ).intervalIntegrable _ _

lemma sin_mul_sin' (a b : ℝ) : sin a * sin b = (cos (a - b) - cos (a + b)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

lemma cos_mul_cos' (a b : ℝ) : cos a * cos b = (cos (a - b) + cos (a + b)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- `∫₀^π sin(n x) sin(j x) dx = (π/2) δ_nj` for positive integers. -/
lemma integral_sin_sin_pi {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    ∫ x in (0:ℝ)..π, sin ((n:ℝ) * x) * sin ((j:ℝ) * x) = if n = j then π / 2 else 0 := by
  have e : (fun x : ℝ => sin ((n:ℝ) * x) * sin ((j:ℝ) * x)) = fun x =>
      (cos (((n - j : ℤ) : ℝ) * x) - cos (((n + j : ℤ) : ℝ) * x)) / 2 := by
    funext x; rw [sin_mul_sin']; push_cast; ring_nf
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_sub, integral_cos_int_pi,
    integral_cos_int_pi]
  · have hq : ((n:ℤ) + j) ≠ 0 := by omega
    by_cases hnj : n = j
    · subst hnj; simp [hq]
    · have hp : ((n:ℤ) - j) ≠ 0 := by omega
      simp [hp, hq, hnj]
  · exact (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- `∫₀^π cos(n x) cos(j x) dx = (π/2) δ_nj` for positive integers. -/
lemma integral_cos_cos_pi {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    ∫ x in (0:ℝ)..π, cos ((n:ℝ) * x) * cos ((j:ℝ) * x) = if n = j then π / 2 else 0 := by
  have e : (fun x : ℝ => cos ((n:ℝ) * x) * cos ((j:ℝ) * x)) = fun x =>
      (cos (((n - j : ℤ) : ℝ) * x) + cos (((n + j : ℤ) : ℝ) * x)) / 2 := by
    funext x; rw [cos_mul_cos']; push_cast; ring_nf
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_add, integral_cos_int_pi,
    integral_cos_int_pi]
  · have hq : ((n:ℤ) + j) ≠ 0 := by omega
    by_cases hnj : n = j
    · subst hnj; simp [hq]
    · have hp : ((n:ℤ) - j) ≠ 0 := by omega
      simp [hp, hq, hnj]
  · exact (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- Change of variable `x = (π/L) ξ` on `[0, L]`. -/
lemma integral_rescale {L : ℝ} (hL : 0 < L) (F : ℝ → ℝ) :
    ∫ ξ in (0:ℝ)..L, F (π / L * ξ) = L / π * ∫ x in (0:ℝ)..π, F x := by
  have hc : π / L ≠ 0 := div_ne_zero Real.pi_pos.ne' hL.ne'
  rw [intervalIntegral.integral_comp_mul_left F hc, smul_eq_mul]
  have : π / L * L = π := by field_simp
  rw [mul_zero, this, inv_div]

/-- `Q.SPECT`, Q254: `f_n = sin(nπξ/L)` vanishes at both ends and has derivative
`k_n cos(k_n ξ)`, `k_n = nπ/L`. -/
theorem sine_mode_props {L : ℝ} (hL : 0 < L) (n : ℕ) (ξ : ℝ) :
    sin (n * π / L * 0) = 0 ∧ sin (n * π / L * L) = 0 ∧
      HasDerivAt (fun x => sin (n * π / L * x)) (n * π / L * cos (n * π / L * ξ)) ξ := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [show (n:ℝ) * π / L * L = n * π by field_simp]; exact Real.sin_nat_mul_pi n
  · have := (hasDerivAt_mul_left (n * π / L) ξ).sin
    convert this using 1; ring

/-- `Q.SPECT`, Q260: `∫₀ᴸ f_n f_j dξ = (L/2) δ_nj`. -/
theorem sine_orthogonality {L : ℝ} (hL : 0 < L) {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    ∫ ξ in (0:ℝ)..L, sin (n * π / L * ξ) * sin (j * π / L * ξ) = if n = j then L / 2 else 0 := by
  have h := integral_rescale hL (fun x => sin ((n:ℝ) * x) * sin ((j:ℝ) * x))
  beta_reduce at h
  have e : ∀ ξ : ℝ, sin (n * π / L * ξ) * sin (j * π / L * ξ) =
      sin (n * (π / L * ξ)) * sin (j * (π / L * ξ)) := fun ξ => by
    rw [show (n:ℝ) * π / L * ξ = n * (π / L * ξ) by ring,
      show (j:ℝ) * π / L * ξ = j * (π / L * ξ) by ring]
  simp_rw [e]
  rw [h, integral_sin_sin_pi hn hj]
  split_ifs
  · field_simp
  · ring

/-- `Q.SPECT`, Q260: `∫₀ᴸ f_n′ f_j′ dξ = (L/2) k_n² δ_nj`. -/
theorem sine_derivative_orthogonality {L : ℝ} (hL : 0 < L) {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    ∫ ξ in (0:ℝ)..L, (n * π / L * cos (n * π / L * ξ)) * (j * π / L * cos (j * π / L * ξ)) =
      if n = j then L / 2 * (n * π / L) ^ 2 else 0 := by
  have h := integral_rescale hL (fun x => cos ((n:ℝ) * x) * cos ((j:ℝ) * x))
  beta_reduce at h
  have e : ∀ ξ : ℝ, (n * π / L * cos (n * π / L * ξ)) * (j * π / L * cos (j * π / L * ξ)) =
      (n * π / L) * (j * π / L) * (cos (n * (π / L * ξ)) * cos (j * (π / L * ξ))) := fun ξ => by
    rw [show (n:ℝ) * π / L * ξ = n * (π / L * ξ) by ring,
      show (j:ℝ) * π / L * ξ = j * (π / L * ξ) by ring]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, h, integral_cos_cos_pi hn hj]
  split_ifs with hnj
  · subst hnj; field_simp
  · ring

/-- `F.WAVE`, F425: `φ_n = √2 sin(nπξ/L)` is orthonormal in `dμ = dξ/L`. -/
theorem flavour_modes_orthonormal {L : ℝ} (hL : 0 < L) {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    1 / L * ∫ ξ in (0:ℝ)..L, (√2 * sin (n * π / L * ξ)) * (√2 * sin (j * π / L * ξ)) =
      if n = j then 1 else 0 := by
  have e : (fun ξ => (√2 * sin (n * π / L * ξ)) * (√2 * sin (j * π / L * ξ))) =
      fun ξ => 2 * (sin (n * π / L * ξ) * sin (j * π / L * ξ)) := by
    funext ξ; rw [show √2 * sin (n * π / L * ξ) * (√2 * sin (j * π / L * ξ)) =
      (√2 * √2) * (sin (n * π / L * ξ) * sin (j * π / L * ξ)) by ring,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [e, intervalIntegral.integral_const_mul, sine_orthogonality hL hn hj]
  split_ifs
  · field_simp
  · ring

/-- `E.VAR`, E316-317: for profiles `h_r = √2 cos n(θ − a)` and `h_s = √2 cos m(θ − b)` the
normalised overlap `⟨h_r, h_s⟩ = (1/2π)∫ h_r h_s dθ` is `cos n(a − b)` for matched degree and zero
otherwise. -/
theorem profile_overlap {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a b : ℝ) :
    1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (√2 * cos (n * (θ - a))) * (√2 * cos (m * (θ - b))) =
      if n = m then cos (n * (a - b)) else 0 := by
  have e : (fun θ => (√2 * cos (n * (θ - a))) * (√2 * cos (m * (θ - b)))) = fun θ =>
      cos (((n - m : ℤ) : ℝ) * θ - (n * a - m * b)) +
        cos (((n + m : ℤ) : ℝ) * θ - (n * a + m * b)) := by
    funext θ
    rw [show √2 * cos (n * (θ - a)) * (√2 * cos (m * (θ - b))) =
      (√2 * √2) * (cos (n * (θ - a)) * cos (m * (θ - b))) by ring,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), cos_mul_cos']
    push_cast; ring_nf
  have hc1 : Continuous fun θ : ℝ => cos (((n - m : ℤ) : ℝ) * θ - (n * a - m * b)) := by fun_prop
  have hc2 : Continuous fun θ : ℝ => cos (((n + m : ℤ) : ℝ) * θ - (n * a + m * b)) := by fun_prop
  rw [e, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    integral_cos_shift_two_pi, integral_cos_shift_two_pi]
  have hq : ((n:ℤ) + m) ≠ 0 := by omega
  by_cases hnm : n = m
  · subst hnm
    rw [ite_eq_left (sub_self _), ite_eq_right hq, ite_eq_left rfl,
      show (n:ℝ) * a - n * b = n * (a - b) by ring, add_zero]
    field_simp
  · have hp : ((n:ℤ) - m) ≠ 0 := by omega
    simp [hp, hq, hnm]

/-- I311-312, G369, E281: the profile `√2 cos n(θ − θ₀)` has `∫φ² dμ = 1` and
`∫φ′² dμ = n²`. -/
theorem profile_normalization {n : ℕ} (hn : 0 < n) (θ₀ : ℝ) :
    1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (√2 * cos (n * (θ - θ₀))) ^ 2 = 1 ∧
      1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (-(√2 * n) * sin (n * (θ - θ₀))) ^ 2 = (n:ℝ) ^ 2 := by
  constructor
  · have := profile_overlap hn hn θ₀ θ₀
    rw [ite_eq_left rfl, sub_self, mul_zero, cos_zero] at this
    have e : (fun θ => (√2 * cos (n * (θ - θ₀))) ^ 2) =
        fun θ => (√2 * cos (n * (θ - θ₀))) * (√2 * cos (n * (θ - θ₀))) := funext fun θ => by ring
    rw [e]; exact this
  · have e : (fun θ => (-(√2 * n) * sin (n * (θ - θ₀))) ^ 2) = fun θ =>
        (n:ℝ) ^ 2 - (n:ℝ) ^ 2 * cos (((2 * n : ℕ) : ℤ) * θ - 2 * n * θ₀) := by
      funext θ
      rw [show (-(√2 * (n:ℝ)) * sin (n * (θ - θ₀))) ^ 2 =
        (√2 * √2) * (n:ℝ) ^ 2 * sin (n * (θ - θ₀)) ^ 2 by ring,
        Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sin_sq]
      rw [show (((2 * n : ℕ) : ℤ) : ℝ) * θ - 2 * n * θ₀ = 2 * (n * (θ - θ₀)) by push_cast; ring,
        Real.cos_two_mul]
      ring
    have h2n : ((2 * n : ℕ) : ℤ) ≠ 0 := by omega
    have hc : Continuous fun θ : ℝ =>
        (n:ℝ) ^ 2 * cos (((2 * n : ℕ) : ℤ) * θ - 2 * n * θ₀) := by fun_prop
    rw [e, intervalIntegral.integral_sub (f := fun _ => (n:ℝ) ^ 2)
      (g := fun θ => (n:ℝ) ^ 2 * cos (((2 * n : ℕ) : ℤ) * θ - 2 * n * θ₀))
      intervalIntegrable_const (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_cos_shift_two_pi, ite_eq_right h2n, intervalIntegral.integral_const]
    have : (2 * π) ≠ 0 := by positivity
    simp only [smul_eq_mul, sub_zero, mul_zero]
    field_simp

/-- I311, G369, E281: the two real profiles `√2 cos nθ` and `√2 sin nθ` at one degree are
orthogonal. -/
theorem profiles_orthogonal (n : ℕ) :
    1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), (√2 * cos (n * θ)) * (√2 * sin (n * θ)) = 0 := by
  have e : (fun θ => (√2 * cos (n * θ)) * (√2 * sin (n * θ))) =
      fun θ => sin (((2 * n : ℕ) : ℤ) * θ) := by
    funext θ
    rw [show √2 * cos (n * θ) * (√2 * sin (n * θ)) = (√2 * √2) * (cos (n * θ) * sin (n * θ)) by
      ring, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (((2 * n : ℕ) : ℤ) : ℝ) * θ = 2 * (n * θ) by push_cast; ring, Real.sin_two_mul]
    ring
  rw [e, integral_sin_int_two_pi]; ring

/-- `Q.MOM`, Q339: `∫₀ᴸ cos(2kπξ/L) sin²(nπξ/L) dξ = −(L/4) δ_kn` for positive integers. -/
theorem cosine_moment_integral {L : ℝ} (hL : 0 < L) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ∫ ξ in (0:ℝ)..L, cos (2 * k * π * ξ / L) * sin (n * π / L * ξ) ^ 2 =
      if k = n then -(L / 4) else 0 := by
  have e : ∀ ξ : ℝ, cos (2 * k * π * ξ / L) * sin (n * π / L * ξ) ^ 2 =
      cos (((2 * k : ℕ) : ℝ) * (π / L * ξ)) / 2 -
        cos (((2 * k : ℕ) : ℝ) * (π / L * ξ)) * cos (((2 * n : ℕ) : ℝ) * (π / L * ξ)) / 2 := by
    intro ξ
    have h1 : 2 * k * π * ξ / L = ((2 * k : ℕ) : ℝ) * (π / L * ξ) := by push_cast; ring
    have h2 : (n:ℝ) * π / L * ξ = n * (π / L * ξ) := by ring
    have h3 : ((2 * n : ℕ) : ℝ) * (π / L * ξ) = 2 * (n * (π / L * ξ)) := by push_cast; ring
    rw [h1, h2, h3, Real.sin_sq, Real.cos_sq (n * (π / L * ξ))]
    ring
  have h2k : 0 < 2 * k := by omega
  have h2n : 0 < 2 * n := by omega
  have h := integral_rescale hL (fun x => cos (((2 * k : ℕ) : ℝ) * x) / 2 -
    cos (((2 * k : ℕ) : ℝ) * x) * cos (((2 * n : ℕ) : ℝ) * x) / 2)
  beta_reduce at h
  simp_rw [e]
  rw [h, intervalIntegral.integral_sub, intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_cos_cos_pi h2k h2n]
  · have h0 : ∫ x in (0:ℝ)..π, cos (((2 * k : ℕ) : ℝ) * x) = 0 := by
      have := integral_cos_int_pi ((2 * k : ℕ) : ℤ)
      rw [ite_eq_right (by omega)] at this
      exact_mod_cast this
    rw [h0]
    by_cases hkn : k = n
    · subst hkn; simp; field_simp; ring
    · have : 2 * k ≠ 2 * n := by omega
      simp [hkn, this]
  · exact ((continuous_cos.comp (continuous_const.mul continuous_id)).div_const _
      ).intervalIntegrable _ _
  · exact (((continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (continuous_cos.comp (continuous_const.mul continuous_id))).div_const _
      ).intervalIntegrable _ _

/-- `T.CONNECT`, T290: `cos(πξ/L) φ_i = (φ_{i+1} + φ_{i−1})/2` with `φ_i = √2 sin(iπξ/L)`; for
`i = 1` the second term is `φ₀ = 0`. -/
theorem flavour_multiplication (L ξ : ℝ) (i : ℕ) :
    cos (π / L * ξ) * (√2 * sin (i * π / L * ξ)) =
      ((√2 * sin ((i + 1 : ℕ) * π / L * ξ)) + (√2 * sin (((i:ℝ) - 1) * π / L * ξ))) / 2 := by
  have h1 : ((i + 1 : ℕ) : ℝ) * π / L * ξ = i * π / L * ξ + π / L * ξ := by push_cast; ring
  have h2 : ((i:ℝ) - 1) * π / L * ξ = i * π / L * ξ - π / L * ξ := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

/-- `T.CONNECT`, T291: the adjacent flavour multiplication matrix
`F_fi = ⟨φ_f, cos(πξ/L) φ_i⟩ = (δ_{f,i+1} + δ_{f,i−1})/2` for positive indices, with `φ₀ = 0`. -/
theorem flavour_multiplication_matrix {L : ℝ} (hL : 0 < L) {f i : ℕ} (hf : 0 < f) (hi : 0 < i) :
    1 / L * ∫ ξ in (0:ℝ)..L, (√2 * sin (f * π / L * ξ)) *
      (cos (π / L * ξ) * (√2 * sin (i * π / L * ξ))) =
      ((if f = i + 1 then 1 else 0) + (if f + 1 = i then 1 else 0)) / 2 := by
  have e : (fun ξ => (√2 * sin (f * π / L * ξ)) * (cos (π / L * ξ) * (√2 * sin (i * π / L * ξ)))) =
      fun ξ => ((√2 * sin (f * π / L * ξ)) * (√2 * sin ((i + 1 : ℕ) * π / L * ξ)) +
        (√2 * sin (f * π / L * ξ)) * (√2 * sin (((i:ℝ) - 1) * π / L * ξ))) / 2 := by
    funext ξ; rw [flavour_multiplication]; ring
  have hc : ∀ r : ℝ, Continuous fun ξ : ℝ => (√2 * sin (f * π / L * ξ)) * (√2 * sin (r * ξ)) :=
    fun r => by fun_prop
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_add]
  rotate_left
  · have := hc (((i + 1 : ℕ) : ℝ) * π / L)
    refine (this.congr fun ξ => ?_).intervalIntegrable _ _
    ring_nf
  · have := hc ((((i:ℝ) - 1)) * π / L)
    refine (this.congr fun ξ => ?_).intervalIntegrable _ _
    ring_nf
  have I1 := flavour_modes_orthonormal hL hf (show 0 < i + 1 by omega)
  have I2 : 1 / L * ∫ ξ in (0:ℝ)..L, (√2 * sin (f * π / L * ξ)) *
      (√2 * sin (((i:ℝ) - 1) * π / L * ξ)) = if f + 1 = i then 1 else 0 := by
    rcases Nat.lt_or_ge 1 i with h | h
    · have hi1 : ((i:ℝ) - 1) = ((i - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hi1, flavour_modes_orthonormal hL hf (show 0 < i - 1 by omega)]
      congr 1
      exact propext ⟨fun h' => by omega, fun h' => by omega⟩
    · have hi1 : i = 1 := by omega
      subst hi1
      simp only [Nat.cast_one, sub_self, zero_mul, zero_div, Real.sin_zero, mul_zero,
        intervalIntegral.integral_zero]
      simp
      omega
  linear_combination (I1 + I2) / 2

/-! ## The signed cosine moment on a finite electric superposition: `Q.MOM` (Q337-341) -/

lemma cos_mul_sin' (a b : ℝ) : cos a * sin b = (sin (a + b) - sin (a - b)) / 2 := by
  rw [Real.sin_add, Real.sin_sub]; ring

/-- `∫₀^{2π} cos(n s) cos(m s) ds = π δ_nm` for positive integers. -/
lemma integral_cc {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∫ s in (0:ℝ)..(2 * π), cos ((n:ℝ) * s) * cos ((m:ℝ) * s) = if n = m then π else 0 := by
  have e : (fun s : ℝ => cos ((n:ℝ) * s) * cos ((m:ℝ) * s)) = fun s =>
      (cos (((n - m : ℤ) : ℝ) * s) + cos (((n + m : ℤ) : ℝ) * s)) / 2 := by
    funext s; rw [cos_mul_cos']; push_cast; ring_nf
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_add, integral_cos_int_two_pi,
    integral_cos_int_two_pi]
  · have hq : ((n:ℤ) + m) ≠ 0 := by omega
    by_cases hnm : n = m
    · subst hnm; simp [hq]
    · have hp : ((n:ℤ) - m) ≠ 0 := by omega
      simp [hp, hq, hnm]
  · exact (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- `∫₀^{2π} sin(n s) sin(m s) ds = π δ_nm` for positive integers. -/
lemma integral_ss {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∫ s in (0:ℝ)..(2 * π), sin ((n:ℝ) * s) * sin ((m:ℝ) * s) = if n = m then π else 0 := by
  have e : (fun s : ℝ => sin ((n:ℝ) * s) * sin ((m:ℝ) * s)) = fun s =>
      (cos (((n - m : ℤ) : ℝ) * s) - cos (((n + m : ℤ) : ℝ) * s)) / 2 := by
    funext s; rw [sin_mul_sin']; push_cast; ring_nf
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_sub, integral_cos_int_two_pi,
    integral_cos_int_two_pi]
  · have hq : ((n:ℤ) + m) ≠ 0 := by omega
    by_cases hnm : n = m
    · subst hnm; simp [hq]
    · have hp : ((n:ℤ) - m) ≠ 0 := by omega
      simp [hp, hq, hnm]
  · exact (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- `∫₀^{2π} cos(n s) sin(m s) ds = 0`. -/
lemma integral_cs (n m : ℕ) :
    ∫ s in (0:ℝ)..(2 * π), cos ((n:ℝ) * s) * sin ((m:ℝ) * s) = 0 := by
  have e : (fun s : ℝ => cos ((n:ℝ) * s) * sin ((m:ℝ) * s)) = fun s =>
      (sin (((n + m : ℤ) : ℝ) * s) - sin (((n - m : ℤ) : ℝ) * s)) / 2 := by
    funext s; rw [cos_mul_sin']; push_cast; ring_nf
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_sub, integral_sin_int_two_pi,
    integral_sin_int_two_pi]
  · ring
  · exact (continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- The cycle integral of a bilinear combination of the four products. -/
lemma integral_four {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A B C D : ℝ) :
    ∫ s in (0:ℝ)..(2 * π), (A * (cos ((n:ℝ) * s) * cos ((m:ℝ) * s)) +
      B * (cos ((n:ℝ) * s) * sin ((m:ℝ) * s)) + C * (sin ((n:ℝ) * s) * cos ((m:ℝ) * s)) +
      D * (sin ((n:ℝ) * s) * sin ((m:ℝ) * s))) = if n = m then π * (A + D) else 0 := by
  have c1 : Continuous fun s : ℝ => A * (cos ((n:ℝ) * s) * cos ((m:ℝ) * s)) := by fun_prop
  have c2 : Continuous fun s : ℝ => B * (cos ((n:ℝ) * s) * sin ((m:ℝ) * s)) := by fun_prop
  have c3 : Continuous fun s : ℝ => C * (sin ((n:ℝ) * s) * cos ((m:ℝ) * s)) := by fun_prop
  have c4 : Continuous fun s : ℝ => D * (sin ((n:ℝ) * s) * sin ((m:ℝ) * s)) := by fun_prop
  have hsc : ∫ s in (0:ℝ)..(2 * π), sin ((n:ℝ) * s) * cos ((m:ℝ) * s) = 0 := by
    have := integral_cs m n
    rw [← this]; congr 1; funext s; ring
  rw [intervalIntegral.integral_add
      (f := fun s : ℝ => A * (cos ((n:ℝ) * s) * cos ((m:ℝ) * s)) +
        B * (cos ((n:ℝ) * s) * sin ((m:ℝ) * s)) + C * (sin ((n:ℝ) * s) * cos ((m:ℝ) * s)))
      (g := fun s : ℝ => D * (sin ((n:ℝ) * s) * sin ((m:ℝ) * s)))
      (((c1.add c2).add c3).intervalIntegrable _ _) (c4.intervalIntegrable _ _),
    intervalIntegral.integral_add
      (f := fun s : ℝ => A * (cos ((n:ℝ) * s) * cos ((m:ℝ) * s)) +
        B * (cos ((n:ℝ) * s) * sin ((m:ℝ) * s)))
      (g := fun s : ℝ => C * (sin ((n:ℝ) * s) * cos ((m:ℝ) * s)))
      ((c1.add c2).intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_add
      (f := fun s : ℝ => A * (cos ((n:ℝ) * s) * cos ((m:ℝ) * s)))
      (g := fun s : ℝ => B * (cos ((n:ℝ) * s) * sin ((m:ℝ) * s)))
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cc hn hm, integral_cs, hsc, integral_ss hn hm]
  split_ifs <;> ring

/-- `ω_n = n π v / L`, the angular frequency of the `n`-th fixed-end mode (Q254). -/
noncomputable def om (v L : ℝ) (n : ℕ) : ℝ := n * π * v / L

/-- One component of the modal coordinate `X_n(τ) = a_n cos ω_nτ + d_n sin ω_nτ` (Q257). -/
noncomputable def Xc (a d : ℕ → ℝ) (v L : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  a n * cos (om v L n * τ) + d n * sin (om v L n * τ)

/-- Its time derivative. -/
noncomputable def Vc (a d : ℕ → ℝ) (v L : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  om v L n * (-(a n) * sin (om v L n * τ) + d n * cos (om v L n * τ))

lemma hasDerivAt_Xc (a d : ℕ → ℝ) (v L : ℝ) (n : ℕ) (τ : ℝ) :
    HasDerivAt (Xc a d v L n) (Vc a d v L n τ) τ := by
  have h1 := ((hasDerivAt_mul_left (om v L n) τ).cos).const_mul (a n)
  have h2 := ((hasDerivAt_mul_left (om v L n) τ).sin).const_mul (d n)
  unfold Xc Vc
  convert h1.add h2 using 1
  ring

/-- One component of the wave `u(τ, ξ) = Σ_{n∈S} f_n(ξ) X_n(τ)`, `f_n = sin(nπξ/L)` (Q257). -/
noncomputable def wave (S : Finset ℕ) (a d : ℕ → ℝ) (v L : ℝ) (τ ξ : ℝ) : ℝ :=
  ∑ n ∈ S, sin (n * π / L * ξ) * Xc a d v L n τ

/-- The same component of `u̇`. -/
noncomputable def waveDot (S : Finset ℕ) (a d : ℕ → ℝ) (v L : ℝ) (τ ξ : ℝ) : ℝ :=
  ∑ n ∈ S, sin (n * π / L * ξ) * Vc a d v L n τ

/-- `waveDot` is the time derivative of `wave`. -/
theorem hasDerivAt_wave (S : Finset ℕ) (a d : ℕ → ℝ) (v L τ ξ : ℝ) :
    HasDerivAt (fun t => wave S a d v L t ξ) (waveDot S a d v L τ ξ) τ := by
  unfold wave waveDot
  exact HasDerivAt.fun_sum fun n _ => (hasDerivAt_Xc a d v L n τ).const_mul _

/-- `Q.MOM`, Q337: `J[g_k](τ) = α ∫₀ᴸ g_k ε(u, u̇) dξ`, `g_k = cos(2kπξ/L)`,
`ε(x, y) = x₁y₂ − x₂y₁`. -/
noncomputable def weightedCirculation (S : Finset ℕ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (α v L : ℝ) (k : ℕ)
    (τ : ℝ) : ℝ :=
  α * ∫ ξ in (0:ℝ)..L, cos (2 * k * π * ξ / L) *
    (wave S a₁ d₁ v L τ ξ * waveDot S a₂ d₂ v L τ ξ - wave S a₂ d₂ v L τ ξ * waveDot S a₁ d₁ v L τ ξ)

/-- The average over one full fundamental period `2π/ω₁` of the free interval. -/
noncomputable def periodAverage (v L : ℝ) (F : ℝ → ℝ) : ℝ :=
  om v L 1 / (2 * π) * ∫ τ in (0:ℝ)..(2 * π / om v L 1), F τ

/-- `J_n = ε(X_n, P_n)` with `P_n = μ Ẋ_n`, `μ = αL/2` (Q262-263), at the clock reading `0`. -/
noncomputable def modalJ (a₁ a₂ d₁ d₂ : ℕ → ℝ) (α v L : ℝ) (n : ℕ) : ℝ :=
  α * L / 2 * (Xc a₁ d₁ v L n 0 * Vc a₂ d₂ v L n 0 - Xc a₂ d₂ v L n 0 * Vc a₁ d₁ v L n 0)

/-- The cross circulation `ε(X_n(τ), Ẋ_m(τ))` of two modes. -/
noncomputable def cross (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L : ℝ) (n m : ℕ) (τ : ℝ) : ℝ :=
  Xc a₁ d₁ v L n τ * Vc a₂ d₂ v L m τ - Xc a₂ d₂ v L n τ * Vc a₁ d₁ v L m τ

lemma cont_Xc (a d : ℕ → ℝ) (v L : ℝ) (n : ℕ) : Continuous (Xc a d v L n) := by
  unfold Xc; fun_prop

lemma cont_Vc (a d : ℕ → ℝ) (v L : ℝ) (n : ℕ) : Continuous (Vc a d v L n) := by
  unfold Vc; fun_prop

lemma cont_cross (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L : ℝ) (n m : ℕ) :
    Continuous (cross a₁ a₂ d₁ d₂ v L n m) := by
  unfold cross
  exact ((cont_Xc _ _ _ _ _).mul (cont_Vc _ _ _ _ _)).sub ((cont_Xc _ _ _ _ _).mul
    (cont_Vc _ _ _ _ _))

/-- Q337 "Distinct temporal frequencies are orthogonal. Within mode n, ε(X_n, Ẋ_n) = J_n/μ":
the period average of the cross circulation is `δ_nm ω_n (a₁d₂ − a₂d₁)_n`. -/
theorem periodAverage_cross {v L : ℝ} (hL : 0 < L) (hv : 0 < v) (a₁ a₂ d₁ d₂ : ℕ → ℝ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    periodAverage v L (cross a₁ a₂ d₁ d₂ v L n m) =
      if n = m then om v L n * (a₁ n * d₂ n - a₂ n * d₁ n) else 0 := by
  have hω1 : 0 < om v L 1 := by unfold om; positivity
  have hω : ∀ j : ℕ, om v L j = j * om v L 1 := fun j => by unfold om; ring
  set A := a₁ n * d₂ m - a₂ n * d₁ m
  set B := a₂ n * a₁ m - a₁ n * a₂ m
  set C := d₁ n * d₂ m - d₂ n * d₁ m
  set D := d₂ n * a₁ m - d₁ n * a₂ m
  have hpt : ∀ τ, cross a₁ a₂ d₁ d₂ v L n m τ = om v L m *
      (fun s => A * (cos ((n:ℝ) * s) * cos ((m:ℝ) * s)) +
        B * (cos ((n:ℝ) * s) * sin ((m:ℝ) * s)) + C * (sin ((n:ℝ) * s) * cos ((m:ℝ) * s)) +
        D * (sin ((n:ℝ) * s) * sin ((m:ℝ) * s))) (om v L 1 * τ) := by
    intro τ
    unfold cross Xc Vc
    rw [hω n, hω m]
    simp only [A, B, C, D]
    rw [show (n:ℝ) * om v L 1 * τ = n * (om v L 1 * τ) by ring,
      show (m:ℝ) * om v L 1 * τ = m * (om v L 1 * τ) by ring]
    ring
  unfold periodAverage
  simp_rw [hpt]
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * π / om v L 1)
    (fun s => A * (cos ((n:ℝ) * s) * cos ((m:ℝ) * s)) +
      B * (cos ((n:ℝ) * s) * sin ((m:ℝ) * s)) + C * (sin ((n:ℝ) * s) * cos ((m:ℝ) * s)) +
      D * (sin ((n:ℝ) * s) * sin ((m:ℝ) * s))) hω1.ne'
  beta_reduce at hsub
  rw [intervalIntegral.integral_const_mul, hsub, smul_eq_mul, mul_zero,
    show om v L 1 * (2 * π / om v L 1) = 2 * π by field_simp, integral_four hn hm]
  by_cases hnm : n = m
  · subst hnm
    rw [ite_eq_left rfl, ite_eq_left rfl]
    simp only [A, D]
    field_simp
    ring
  · rw [ite_eq_right hnm, ite_eq_right hnm]; ring

/-- Q337: the antisymmetric product of the two components of a finite superposition is the double
sum of mode-pair cross circulations. -/
lemma circulation_expand (S : Finset ℕ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (v L τ ξ : ℝ) :
    wave S a₁ d₁ v L τ ξ * waveDot S a₂ d₂ v L τ ξ - wave S a₂ d₂ v L τ ξ * waveDot S a₁ d₁ v L τ ξ =
      ∑ n ∈ S, ∑ m ∈ S, (sin (n * π / L * ξ) * sin (m * π / L * ξ)) *
        cross a₁ a₂ d₁ d₂ v L n m τ := by
  unfold wave waveDot cross
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro n _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro m _
  ring

/-- `Q.MOM`, Q337-341 (finite superposition): for every `k ≥ 1` the full-period average of the
signed cosine moment is `⟨J[g_k]⟩ = −J_k/2`, where `J_k` is the modal circulation of the `k`-th
mode (zero if that mode is absent). -/
theorem signed_cosine_readout {α v L : ℝ} (hL : 0 < L) (hv : 0 < v) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) (a₁ a₂ d₁ d₂ : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    periodAverage v L (weightedCirculation S a₁ a₂ d₁ d₂ α v L k) =
      -(if k ∈ S then modalJ a₁ a₂ d₁ d₂ α v L k else 0) / 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ, c = fun n m : ℕ => ∫ ξ in (0:ℝ)..L,
      cos (2 * k * π * ξ / L) * (sin ((n:ℝ) * π / L * ξ) * sin ((m:ℝ) * π / L * ξ)) := ⟨_, rfl⟩
  -- Step A: the spatial integral for each clock reading
  have hsp : ∀ τ, weightedCirculation S a₁ a₂ d₁ d₂ α v L k τ =
      α * ∑ n ∈ S, ∑ m ∈ S, cross a₁ a₂ d₁ d₂ v L n m τ * c n m := by
    intro τ
    unfold weightedCirculation
    congr 1
    have hct : ∀ n m : ℕ, Continuous fun ξ : ℝ => cross a₁ a₂ d₁ d₂ v L n m τ *
        (cos (2 * k * π * ξ / L) * (sin (n * π / L * ξ) * sin (m * π / L * ξ))) :=
      fun n m => by fun_prop
    calc ∫ ξ in (0:ℝ)..L, cos (2 * k * π * ξ / L) * (wave S a₁ d₁ v L τ ξ *
          waveDot S a₂ d₂ v L τ ξ - wave S a₂ d₂ v L τ ξ * waveDot S a₁ d₁ v L τ ξ)
        = ∫ ξ in (0:ℝ)..L, ∑ n ∈ S, ∑ m ∈ S, cross a₁ a₂ d₁ d₂ v L n m τ *
            (cos (2 * k * π * ξ / L) * (sin (n * π / L * ξ) * sin (m * π / L * ξ))) := by
          apply intervalIntegral.integral_congr
          intro ξ _
          simp only
          rw [circulation_expand, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          ring
      _ = ∑ n ∈ S, ∑ m ∈ S, ∫ ξ in (0:ℝ)..L, cross a₁ a₂ d₁ d₂ v L n m τ *
            (cos (2 * k * π * ξ / L) * (sin (n * π / L * ξ) * sin (m * π / L * ξ))) := by
          rw [intervalIntegral.integral_finsetSum (fun n _ =>
            (continuous_finsetSum S fun m _ => hct n m).intervalIntegrable _ _)]
          apply Finset.sum_congr rfl; intro n _
          exact intervalIntegral.integral_finsetSum (fun m _ => (hct n m).intervalIntegrable _ _)
      _ = ∑ n ∈ S, ∑ m ∈ S, cross a₁ a₂ d₁ d₂ v L n m τ * c n m := by
          apply Finset.sum_congr rfl; intro n _
          apply Finset.sum_congr rfl; intro m _
          rw [intervalIntegral.integral_const_mul, hc]
  -- Step B: the period average of the double sum
  have hcc : ∀ n m, Continuous fun τ => cross a₁ a₂ d₁ d₂ v L n m τ * c n m :=
    fun n m => (cont_cross _ _ _ _ _ _ n m).mul continuous_const
  have hin : ∀ n, ∫ τ in (0:ℝ)..(2 * π / om v L 1), ∑ m ∈ S, cross a₁ a₂ d₁ d₂ v L n m τ * c n m
      = ∑ m ∈ S, ∫ τ in (0:ℝ)..(2 * π / om v L 1), cross a₁ a₂ d₁ d₂ v L n m τ * c n m :=
    fun n => intervalIntegral.integral_finsetSum (fun m _ => (hcc n m).intervalIntegrable _ _)
  have hB : periodAverage v L (weightedCirculation S a₁ a₂ d₁ d₂ α v L k) =
      α * ∑ n ∈ S, ∑ m ∈ S, periodAverage v L (cross a₁ a₂ d₁ d₂ v L n m) * c n m := by
    unfold periodAverage
    simp_rw [hsp]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun n _ =>
      (continuous_finsetSum S fun m _ => hcc n m).intervalIntegrable _ _)]
    simp_rw [hin, intervalIntegral.integral_mul_const]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro m _
    ring
  -- Step C: only the diagonal survives
  have hC : ∀ n ∈ S, ∑ m ∈ S, periodAverage v L (cross a₁ a₂ d₁ d₂ v L n m) * c n m =
      om v L n * (a₁ n * d₂ n - a₂ n * d₁ n) * c n n := by
    intro n hn
    rw [Finset.sum_eq_single n]
    · rw [periodAverage_cross hL hv _ _ _ _ (hS n hn) (hS n hn), ite_eq_left rfl]
    · intro m hm hmn
      rw [periodAverage_cross hL hv _ _ _ _ (hS n hn) (hS m hm), ite_eq_right (Ne.symm hmn)]
      ring
    · intro h; exact absurd hn h
  have hcnn : ∀ n ∈ S, om v L n * (a₁ n * d₂ n - a₂ n * d₁ n) * c n n =
      om v L n * (a₁ n * d₂ n - a₂ n * d₁ n) * (if k = n then -(L / 4) else 0) := by
    intro n hn
    congr 1
    rw [hc]
    beta_reduce
    have hm2 : ∀ ξ : ℝ, sin (n * π / L * ξ) * sin (n * π / L * ξ) = sin (n * π / L * ξ) ^ 2 :=
      fun ξ => by ring
    simp_rw [hm2]
    exact cosine_moment_integral hL hk (hS n hn)
  rw [hB, Finset.sum_congr rfl hC, Finset.sum_congr rfl hcnn]
  -- Step D: the sum collapses at `k`
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  unfold modalJ Xc Vc
  simp only [mul_zero, cos_zero, sin_zero]
  split_ifs <;> ring

end Patterns.Analysis.Spectra

/-! ## Axiom audit -/

#print axioms Patterns.Analysis.Spectra.harmonic_classification
#print axioms Patterns.Analysis.Spectra.harmonic_deriv
#print axioms Patterns.Analysis.Spectra.eigen_integral_identity
#print axioms Patterns.Analysis.Spectra.dirichlet_spectrum
#print axioms Patterns.Analysis.Spectra.periodic_spectrum
#print axioms Patterns.Analysis.Spectra.twisted_spectrum
#print axioms Patterns.Analysis.Spectra.sine_mode_props
#print axioms Patterns.Analysis.Spectra.sine_orthogonality
#print axioms Patterns.Analysis.Spectra.sine_derivative_orthogonality
#print axioms Patterns.Analysis.Spectra.flavour_modes_orthonormal
#print axioms Patterns.Analysis.Spectra.profile_overlap
#print axioms Patterns.Analysis.Spectra.profile_normalization
#print axioms Patterns.Analysis.Spectra.profiles_orthogonal
#print axioms Patterns.Analysis.Spectra.cosine_moment_integral
#print axioms Patterns.Analysis.Spectra.flavour_multiplication
#print axioms Patterns.Analysis.Spectra.flavour_multiplication_matrix
#print axioms Patterns.Analysis.Spectra.hasDerivAt_wave
#print axioms Patterns.Analysis.Spectra.periodAverage_cross
#print axioms Patterns.Analysis.Spectra.circulation_expand
#print axioms Patterns.Analysis.Spectra.signed_cosine_readout
