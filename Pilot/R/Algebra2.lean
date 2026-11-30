import Pilot.R.Leaves
import Patterns.Analysis.Spectra
import Patterns.Finite.Algebra
import Patterns.Finite.Joint

/-!
# Pilot.R.Algebra2: modal, event and receiver repairs (track R, decomposition pilot, 29 November 2026)

Faithful statements and closures for `Q.SCALE.family.general`, `T.PARTNER.squeeze`, `S.EVENT.momentum`,
`T.EVENT.momentum`, `E2.P3.T.endstate`, `E.IMAGE.energies` and `E.EXT.witness`.
-/

open Real Set Patterns.Analysis.Spectra

namespace Pilot.R.Elec

/-- `J_n(τ) = ε(X_n, P_n)`, `P_n = μẊ_n`, `μ = αL/2`, for general modal Cauchy data `a_n, d_n ∈ ℝ²` given by
their two components (Q259-263). -/
noncomputable def Jn (α v L : ℝ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  α * L / 2 * (Xc a₁ d₁ v L n τ * Vc a₂ d₂ v L n τ - Xc a₂ d₂ v L n τ * Vc a₁ d₁ v L n τ)

/-- `E_n(τ) = (μ/2)(|Ẋ_n|² + ω_n²|X_n|²)` (Q263). -/
noncomputable def En (α v L : ℝ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  α * L / 2 / 2 * (Vc a₁ d₁ v L n τ ^ 2 + Vc a₂ d₂ v L n τ ^ 2 +
    om v L n ^ 2 * (Xc a₁ d₁ v L n τ ^ 2 + Xc a₂ d₂ v L n τ ^ 2))

/-- The modal action `I_n = E_n/ω_n` (I-q 163). -/
noncomputable def In (α v L : ℝ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  En α v L a₁ a₂ d₁ d₂ n τ / om v L n

/-- The determinant form `J_n = μω_n ε(a_n, d_n)` at every clock reading. -/
lemma Jn_det (α v L : ℝ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ) (τ : ℝ) :
    Jn α v L a₁ a₂ d₁ d₂ n τ = α * L / 2 * om v L n * (a₁ n * d₂ n - a₂ n * d₁ n) := by
  unfold Jn Xc Vc
  have h := Real.sin_sq_add_cos_sq (om v L n * τ)
  linear_combination (α * L / 2 * om v L n * (a₁ n * d₂ n - a₂ n * d₁ n)) * h

/-- `E_n = (μ/2)ω_n²(|a_n|² + |d_n|²)` at every clock reading. -/
lemma En_det (α v L : ℝ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ) (τ : ℝ) :
    En α v L a₁ a₂ d₁ d₂ n τ =
      α * L / 2 / 2 * om v L n ^ 2 * (a₁ n ^ 2 + a₂ n ^ 2 + d₁ n ^ 2 + d₂ n ^ 2) := by
  unfold En Xc Vc
  have h := Real.sin_sq_add_cos_sq (om v L n * τ)
  linear_combination (α * L / 2 / 2 * om v L n ^ 2 * (a₁ n ^ 2 + a₂ n ^ 2 + d₁ n ^ 2 + d₂ n ^ 2)) * h

/-- The circulation `J_Q = Σ_n J_n` (Q264), over all modes. -/
noncomputable def JQ (α v L : ℝ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) : ℝ := ∑' n, Jn α v L a₁ a₂ d₁ d₂ n 0

/-- The logarithmic scale coordinates `(ln λ_L, ln λ_v, ln λ_α, ln λ_κ, ln λ_s)`: the functional
`ln λ_κ + ln λ_s` fixed by an absolute primitive spacing. -/
noncomputable def ellSpacing : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x 3 + x 4
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The pair `(ln λ_κ + ln λ_s, ln λ_κ)` fixed by the spacing and the stopping slope. -/
noncomputable def ellBoth : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 3 + x 4, x 3]
  map_add' x y := by
    funext i; fin_cases i <;> simp only [Pi.add_apply] <;> simp <;> ring
  map_smul' c x := by
    funext i; fin_cases i <;> simp <;> ring

lemma ellSpacing_apply (x : Fin 5 → ℝ) : ellSpacing x = x 3 + x 4 := rfl
lemma ellBoth_apply (x : Fin 5 → ℝ) : ellBoth x = ![x 3 + x 4, x 3] := rfl

lemma ellSpacing_surj : Function.Surjective ellSpacing := fun t =>
  ⟨Pi.single 3 t, by rw [ellSpacing_apply]; simp⟩

lemma ellBoth_surj : Function.Surjective ellBoth := by
  intro y
  refine ⟨Pi.single 3 (y 1) + Pi.single 4 (y 0 - y 1), ?_⟩
  rw [ellBoth_apply]
  funext i
  fin_cases i <;> simp

end Pilot.R.Elec

open Pilot.R.Elec

/-- **Faithful statement of `Q.SCALE.family.general`** (Q431-437). Source: "For arbitrary positive
`λ_L, λ_v, λ_α, λ_κ, λ_s`, set `c′ = (λ_L L, λ_v v, λ_α α, λ_κ κ, λ_s s_*)`. Compare corresponding preparations at
equal fractional position and phase. Scale both modal Cauchy coefficients `a_n, d_n` by `√(λ_s/(λ_αλ_v))`. Since
`μω_n = αnπv/2`, equation (1), or its determinant form for general modal data, gives `J_n′ = λ_sJ_n,
I_n′ = λ_sI_n, E_n′ = λ_s(λ_v/λ_L)E_n, q_i′ = λ_κλ_sq_i`. Every signed-return test, whole ratio, fractional share
ratio and charge balance in reference units is unchanged. Each scale can vary independently. ... If an absolute
primitive spacing is supplied, restrict the family by `λ_κλ_s = 1`: four directions remain. If the stopping slope
is supplied too, `λ_κ = λ_s = 1`: three remain." For general modal data on every mode and every clock reading (the
scaled wave read at the same phase `τ′ = (λ_L/λ_v)τ`), with every whole's charge given by P5 (**UNTRACED**); the
restrictions as subspaces of the five logarithmic scale directions. Audit (LEAN-3, M): "Offered for Q424-435 but
proves only the axis-aligned single-mode ellipse; source claims general Cauchy data a_n, d_n (determinant form),
all modes, invariance of every test, and the 4- and 3-direction restrictions. No goal." -/
def Pilot.Faithful.Q_SCALE_family_general : Prop :=
  ∀ (L v α κ s lL lv lα lκ ls : ℝ), 0 < L → 0 < v → 0 < α → 0 < κ → 0 < s →
    0 < lL → 0 < lv → 0 < lα → 0 < lκ → 0 < ls →
    -- one preparation: the scaled wave at equal fractional position and phase
    (∀ (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ) (τ : ℝ),
      Xc (fun k => Real.sqrt (ls / (lα * lv)) * a₁ k) (fun k => Real.sqrt (ls / (lα * lv)) * d₁ k)
          (lv * v) (lL * L) n (lL / lv * τ) = Real.sqrt (ls / (lα * lv)) * Xc a₁ d₁ v L n τ ∧
      Xc (fun k => Real.sqrt (ls / (lα * lv)) * a₂ k) (fun k => Real.sqrt (ls / (lα * lv)) * d₂ k)
          (lv * v) (lL * L) n (lL / lv * τ) = Real.sqrt (ls / (lα * lv)) * Xc a₂ d₂ v L n τ ∧
      ∀ τ' : ℝ,
        Jn (lα * α) (lv * v) (lL * L) (fun k => Real.sqrt (ls / (lα * lv)) * a₁ k)
          (fun k => Real.sqrt (ls / (lα * lv)) * a₂ k) (fun k => Real.sqrt (ls / (lα * lv)) * d₁ k)
          (fun k => Real.sqrt (ls / (lα * lv)) * d₂ k) n τ' = ls * Jn α v L a₁ a₂ d₁ d₂ n τ ∧
        In (lα * α) (lv * v) (lL * L) (fun k => Real.sqrt (ls / (lα * lv)) * a₁ k)
          (fun k => Real.sqrt (ls / (lα * lv)) * a₂ k) (fun k => Real.sqrt (ls / (lα * lv)) * d₁ k)
          (fun k => Real.sqrt (ls / (lα * lv)) * d₂ k) n τ' = ls * In α v L a₁ a₂ d₁ d₂ n τ ∧
        En (lα * α) (lv * v) (lL * L) (fun k => Real.sqrt (ls / (lα * lv)) * a₁ k)
          (fun k => Real.sqrt (ls / (lα * lv)) * a₂ k) (fun k => Real.sqrt (ls / (lα * lv)) * d₁ k)
          (fun k => Real.sqrt (ls / (lα * lv)) * d₂ k) n τ' = ls * (lv / lL) * En α v L a₁ a₂ d₁ d₂ n τ) ∧
    -- several wholes, each with its own modal data and its charge by P5
    (∀ (N : ℕ) (A₁ A₂ D₁ D₂ : Fin N → ℕ → ℝ) (q q' : Fin N → ℝ),
      (∀ i, Pilot.Leaf.H_P5 (q i) κ (JQ α v L (A₁ i) (A₂ i) (D₁ i) (D₂ i))) →
      (∀ i, Pilot.Leaf.H_P5 (q' i) (lκ * κ) (JQ (lα * α) (lv * v) (lL * L)
        (fun k => Real.sqrt (ls / (lα * lv)) * A₁ i k) (fun k => Real.sqrt (ls / (lα * lv)) * A₂ i k)
        (fun k => Real.sqrt (ls / (lα * lv)) * D₁ i k) (fun k => Real.sqrt (ls / (lα * lv)) * D₂ i k))) →
      (∀ i, JQ (lα * α) (lv * v) (lL * L)
        (fun k => Real.sqrt (ls / (lα * lv)) * A₁ i k) (fun k => Real.sqrt (ls / (lα * lv)) * A₂ i k)
        (fun k => Real.sqrt (ls / (lα * lv)) * D₁ i k) (fun k => Real.sqrt (ls / (lα * lv)) * D₂ i k) =
          ls * JQ α v L (A₁ i) (A₂ i) (D₁ i) (D₂ i)) ∧
      (∀ i, q' i = lκ * ls * q i) ∧
      (∀ i j, q' i / q' j = q i / q j) ∧
      (∀ c : Fin N → ℝ, (∑ i, c i * q' i = 0 ↔ ∑ i, c i * q i = 0)) ∧
      (∀ i, JQ (lα * α) (lv * v) (lL * L)
        (fun k => Real.sqrt (ls / (lα * lv)) * A₁ i k) (fun k => Real.sqrt (ls / (lα * lv)) * A₂ i k)
        (fun k => Real.sqrt (ls / (lα * lv)) * D₁ i k) (fun k => Real.sqrt (ls / (lα * lv)) * D₂ i k) /
          (ls * s) = JQ α v L (A₁ i) (A₂ i) (D₁ i) (D₂ i) / s)) ∧
    -- the restrictions, in the logarithmic coordinates of the five scales
    (lκ * ls = 1 ↔ ellSpacing ![Real.log lL, Real.log lv, Real.log lα, Real.log lκ, Real.log ls] = 0) ∧
    ((lκ = 1 ∧ ls = 1) ↔ ellBoth ![Real.log lL, Real.log lv, Real.log lα, Real.log lκ, Real.log ls] = 0) ∧
    Module.finrank ℝ (LinearMap.ker ellSpacing) = 4 ∧ Module.finrank ℝ (LinearMap.ker ellBoth) = 3

theorem Pilot.Closed.Q_SCALE_family_general : Pilot.Faithful.Q_SCALE_family_general := by
  intro L v α κ s lL lv lα lκ ls hL hv hα hκ hs hlL hlv hlα hlκ hls
  set σ := Real.sqrt (ls / (lα * lv)) with hσ
  have hσ2 : σ ^ 2 = ls / (lα * lv) := Real.sq_sqrt (by positivity)
  have hom : ∀ n : ℕ, om (lv * v) (lL * L) n = lv / lL * om v L n := by
    intro n; unfold om; field_simp
  have hJ : ∀ (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ) (τ τ' : ℝ),
      Jn (lα * α) (lv * v) (lL * L) (fun k => σ * a₁ k) (fun k => σ * a₂ k) (fun k => σ * d₁ k)
        (fun k => σ * d₂ k) n τ' = ls * Jn α v L a₁ a₂ d₁ d₂ n τ := by
    intro a₁ a₂ d₁ d₂ n τ τ'
    rw [Jn_det, Jn_det, hom]
    have : lα * α * (lL * L) / 2 * (lv / lL * om v L n) *
        (σ * a₁ n * (σ * d₂ n) - σ * a₂ n * (σ * d₁ n)) =
        lα * lv * σ ^ 2 * (α * L / 2 * om v L n * (a₁ n * d₂ n - a₂ n * d₁ n)) := by
      field_simp
    rw [this, hσ2]; field_simp
  have hE : ∀ (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ) (τ τ' : ℝ),
      En (lα * α) (lv * v) (lL * L) (fun k => σ * a₁ k) (fun k => σ * a₂ k) (fun k => σ * d₁ k)
        (fun k => σ * d₂ k) n τ' = ls * (lv / lL) * En α v L a₁ a₂ d₁ d₂ n τ := by
    intro a₁ a₂ d₁ d₂ n τ τ'
    rw [En_det, En_det, hom]
    have : lα * α * (lL * L) / 2 / 2 * (lv / lL * om v L n) ^ 2 *
        ((σ * a₁ n) ^ 2 + (σ * a₂ n) ^ 2 + (σ * d₁ n) ^ 2 + (σ * d₂ n) ^ 2) =
        lα * lv * σ ^ 2 * (lv / lL) *
          (α * L / 2 / 2 * om v L n ^ 2 * (a₁ n ^ 2 + a₂ n ^ 2 + d₁ n ^ 2 + d₂ n ^ 2)) := by
      field_simp
    rw [this, hσ2]; field_simp
  have hJQ : ∀ (a₁ a₂ d₁ d₂ : ℕ → ℝ), JQ (lα * α) (lv * v) (lL * L) (fun k => σ * a₁ k)
      (fun k => σ * a₂ k) (fun k => σ * d₁ k) (fun k => σ * d₂ k) = ls * JQ α v L a₁ a₂ d₁ d₂ := by
    intro a₁ a₂ d₁ d₂
    unfold JQ
    rw [← tsum_mul_left]
    congr 1; funext n
    exact hJ a₁ a₂ d₁ d₂ n 0 0
  refine ⟨fun a₁ a₂ d₁ d₂ n τ => ⟨?_, ?_, fun τ' => ⟨hJ a₁ a₂ d₁ d₂ n τ τ', ?_, hE a₁ a₂ d₁ d₂ n τ τ'⟩⟩,
    fun N A₁ A₂ D₁ D₂ q q' hq hq' => ?_, ?_, ?_, ?_, ?_⟩
  · unfold Xc; rw [hom, show lv / lL * om v L n * (lL / lv * τ) = om v L n * τ by field_simp]; ring
  · unfold Xc; rw [hom, show lv / lL * om v L n * (lL / lv * τ) = om v L n * τ by field_simp]; ring
  · unfold In
    rw [hE a₁ a₂ d₁ d₂ n τ τ', hom]
    by_cases h0 : om v L n = 0
    · rw [h0]; simp
    · field_simp
  · have hq'' : ∀ i, q' i = lκ * ls * q i := by
      intro i
      rw [hq' i, hJQ, hq i]; ring
    refine ⟨fun i => hJQ _ _ _ _, hq'', fun i j => ?_, fun c => ?_, fun i => ?_⟩
    · rw [hq'' i, hq'' j]
      by_cases hj : q j = 0
      · simp [hj]
      · field_simp
    · simp_rw [hq'']
      have : ∑ i, c i * (lκ * ls * q i) = lκ * ls * ∑ i, c i * q i := by
        rw [Finset.mul_sum]; congr 1; funext i; ring
      rw [this]
      constructor
      · intro h; exact (mul_eq_zero.1 h).resolve_left (by positivity)
      · intro h; rw [h, mul_zero]
    · rw [hJQ]; field_simp
  · have hv : ellSpacing ![Real.log lL, Real.log lv, Real.log lα, Real.log lκ, Real.log ls] =
        Real.log lκ + Real.log ls := rfl
    rw [hv, ← Real.log_mul hlκ.ne' hls.ne']
    constructor
    · intro h; rw [h, Real.log_one]
    · intro h
      exact Real.eq_one_of_pos_of_log_eq_zero (by positivity) h
  · have hv : ellBoth ![Real.log lL, Real.log lv, Real.log lα, Real.log lκ, Real.log ls] =
        ![Real.log lκ + Real.log ls, Real.log lκ] := rfl
    rw [hv]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, h2, Real.log_one]
      funext i; fin_cases i <;> simp
    · intro h
      have h0 : Real.log lκ + Real.log ls = 0 := congrFun h 0
      have h1 : Real.log lκ = 0 := congrFun h 1
      rw [h1, zero_add] at h0
      exact ⟨Real.eq_one_of_pos_of_log_eq_zero hlκ h1, Real.eq_one_of_pos_of_log_eq_zero hls h0⟩
  · have h := LinearMap.finrank_range_add_finrank_ker ellSpacing
    rw [LinearMap.range_eq_top.2 ellSpacing_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h
    omega
  · have h := LinearMap.finrank_range_add_finrank_ker ellBoth
    rw [LinearMap.range_eq_top.2 ellBoth_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    omega

/-! ## T.PARTNER.squeeze -/

namespace Pilot.R.Elec

/-- One component of a modal coefficient vector supported on the modes `1, 2, 4`. -/
def on124 (x₁ x₂ x₄ : ℝ) : ℕ → ℝ := fun k => if k = 1 then x₁ else if k = 2 then x₂ else if k = 4 then x₄ else 0

/-- `cosh x` within `|x|¹⁰ · 11/(10!·10)` of the even part of the order-10 exponential partial sum. -/
lemma cosh_near (x : ℝ) (hx : |x| ≤ 1) :
    |Real.cosh x - (∑ m ∈ Finset.range 10, x ^ m / m.factorial +
        ∑ m ∈ Finset.range 10, (-x) ^ m / m.factorial) / 2| ≤
      |x| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) := by
  have h1 := Real.exp_bound hx (n := 10) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 10) (by norm_num)
  rw [abs_neg] at h2
  rw [Real.cosh_eq]
  have : Real.exp x / 2 + Real.exp (-x) / 2 - (∑ m ∈ Finset.range 10, x ^ m / m.factorial +
      ∑ m ∈ Finset.range 10, (-x) ^ m / m.factorial) / 2 =
      ((Real.exp x - ∑ m ∈ Finset.range 10, x ^ m / m.factorial) +
        (Real.exp (-x) - ∑ m ∈ Finset.range 10, (-x) ^ m / m.factorial)) / 2 := by ring
  rw [show (Real.exp x + Real.exp (-x)) / 2 = Real.exp x / 2 + Real.exp (-x) / 2 by ring, this,
    abs_div, abs_two]
  have := abs_add_le (Real.exp x - ∑ m ∈ Finset.range 10, x ^ m / m.factorial)
    (Real.exp (-x) - ∑ m ∈ Finset.range 10, (-x) ^ m / m.factorial)
  linarith

lemma cosh_lo : Real.cosh (49493291 / 10 ^ 8) < 9 / 8 := by
  have h := cosh_near (49493291 / 10 ^ 8) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_le] at h
  have hv : (∑ m ∈ Finset.range 10, ((49493291 : ℝ) / 10 ^ 8) ^ m / m.factorial +
      ∑ m ∈ Finset.range 10, (-((49493291 : ℝ) / 10 ^ 8)) ^ m / m.factorial) / 2 +
      |(49493291 : ℝ) / 10 ^ 8| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) < 9 / 8 := by
    rw [abs_of_pos (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
    norm_num
  linarith [h.2]

lemma cosh_hi : 9 / 8 < Real.cosh (49493293 / 10 ^ 8) := by
  have h := cosh_near (49493293 / 10 ^ 8) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_le] at h
  have hv : 9 / 8 < (∑ m ∈ Finset.range 10, ((49493293 : ℝ) / 10 ^ 8) ^ m / m.factorial +
      ∑ m ∈ Finset.range 10, (-((49493293 : ℝ) / 10 ^ 8)) ^ m / m.factorial) / 2 -
      |(49493293 : ℝ) / 10 ^ 8| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) := by
    rw [abs_of_pos (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
    norm_num
  linarith [h.1]

end Pilot.R.Elec

/-- **Faithful statement of `T.PARTNER.squeeze`** (T337). Source, the `Ξ_cc⁺` column: "`q = +Δ`,
`r = (−1, 1, 0, 2, 0)` on AS-P11 ... Modes `1, 2, 4` with senses `−, +, +` and squared amplitudes `J_*/(μω₁),
J_*/(2μω₁), J_*/(2μω₁)`. Minimum `11E_*`. The `Λ_c⁺K⁻π⁺` daughter floors total `12E_*`. Squeezing mode four gives
`3 + 8cosh(2u) = 12`, hence `|u| = arcosh(9/8)/2 = 0.24746646`." On the electric interval, the preparation has the
circular lines `1` (sense `−`) and `2` (sense `+`) and line `4` (sense `+`) squeezed by `e^{±u}`; its modal
circulations are `−J_*, J_*, 2J_*` for every `u` (squeezing keeps them), its energy is `E_*(3 + 8cosh 2u)` with
`E_* = ω₁J_*` (so `11E_*` at `u = 0`), it reaches the daughter floor `12E_*` exactly when
`|u| = arcosh(9/8)/2`, and that number is `0.24746646` to eight places. The assignment `r` is AS-P11's
(**UNTRACED**/**IMPORT** at source). Audit (LEAN-3, M): "Lean assumes 3+8cosh(2u) = 12 and derives cosh(2u) = 9/8;
the squeezed-energy formula and |u| = arcosh(9/8)/2 = 0.24746646 are not proved." -/
def Pilot.Faithful.T_PARTNER_squeeze : Prop :=
  ∀ (α v L Js : ℝ), 0 < α → 0 < v → 0 < L → 0 < Js →
  ∀ u : ℝ,
    -- the preparation, component 1 = cosine amplitudes, component 2 = sine amplitudes
    let r₁ := Real.sqrt (Js / (α * L / 2 * om v L 1))
    let r₂ := Real.sqrt (Js / (2 * (α * L / 2 * om v L 1)))
    let a₁ := on124 r₁ r₂ (r₂ * Real.exp u)
    let d₂ := on124 (-r₁) r₂ (r₂ * Real.exp (-u))
    Jn α v L a₁ (fun _ => 0) (fun _ => 0) d₂ 1 0 = -Js ∧
    Jn α v L a₁ (fun _ => 0) (fun _ => 0) d₂ 2 0 = Js ∧
    Jn α v L a₁ (fun _ => 0) (fun _ => 0) d₂ 4 0 = 2 * Js ∧
    En α v L a₁ (fun _ => 0) (fun _ => 0) d₂ 1 0 + En α v L a₁ (fun _ => 0) (fun _ => 0) d₂ 2 0 +
        En α v L a₁ (fun _ => 0) (fun _ => 0) d₂ 4 0 = om v L 1 * Js * (3 + 8 * Real.cosh (2 * u)) ∧
    (u = 0 → om v L 1 * Js * (3 + 8 * Real.cosh (2 * u)) = 11 * (om v L 1 * Js)) ∧
    (om v L 1 * Js * (3 + 8 * Real.cosh (2 * u)) = 12 * (om v L 1 * Js) ↔
      |u| = Real.arcosh (9 / 8) / 2) ∧
    |Real.arcosh (9 / 8) / 2 - 24746646 / 10 ^ 8| < 5 / 10 ^ 9

theorem Pilot.Closed.T_PARTNER_squeeze : Pilot.Faithful.T_PARTNER_squeeze := by
  intro α v L Js hα hv hL hJ u
  simp only
  have hom1 : 0 < om v L 1 := by unfold om; positivity
  have hom : ∀ n : ℕ, om v L n = n * om v L 1 := by intro n; unfold om; ring
  have hμ : 0 < α * L / 2 * om v L 1 := by positivity
  have hr1 : Real.sqrt (Js / (α * L / 2 * om v L 1)) ^ 2 = Js / (α * L / 2 * om v L 1) :=
    Real.sq_sqrt (by positivity)
  have hr2 : Real.sqrt (Js / (2 * (α * L / 2 * om v L 1))) ^ 2 = Js / (2 * (α * L / 2 * om v L 1)) :=
    Real.sq_sqrt (by positivity)
  have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hc : Real.exp u ^ 2 + Real.exp (-u) ^ 2 = 2 * Real.cosh (2 * u) := by
    rw [Real.cosh_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    push_cast; ring_nf
  set r₁ := Real.sqrt (Js / (α * L / 2 * om v L 1))
  set r₂ := Real.sqrt (Js / (2 * (α * L / 2 * om v L 1)))
  have key : om v L 1 * Js * (3 + 8 * Real.cosh (2 * u)) = 12 * (om v L 1 * Js) ↔
      Real.cosh (2 * u) = 9 / 8 := by
    constructor
    · intro h
      have : om v L 1 * Js * (8 * Real.cosh (2 * u) - 9) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
    · intro h; rw [h]; ring
  refine ⟨?_, ?_, ?_, ?_, fun h0 => by rw [h0]; simp; ring, ?_, ?_⟩
  · rw [Jn_det]; simp only [on124]; norm_num
    field_simp
    rw [hr1]; field_simp
  · rw [Jn_det, hom 2]; simp only [on124]; norm_num
    rw [show α * L / 2 * (2 * om v L 1) * (r₂ * r₂) = 2 * (α * L / 2 * om v L 1) * r₂ ^ 2 by ring, hr2]
    field_simp
  · rw [Jn_det, hom 4]; simp only [on124]; norm_num
    rw [show α * L / 2 * (4 * om v L 1) * (r₂ * Real.exp u * (r₂ * Real.exp (-u))) =
      2 * (2 * (α * L / 2 * om v L 1)) * r₂ ^ 2 * (Real.exp u * Real.exp (-u)) by ring, hr2, he]
    field_simp
  · rw [En_det, En_det, En_det, hom 2, hom 4]
    simp only [on124]; norm_num
    have e1 : α * L / 2 / 2 * om v L 1 ^ 2 * (r₁ ^ 2 + r₁ ^ 2) = om v L 1 * Js := by
      rw [hr1]; field_simp; ring
    have e2 : α * L / 2 / 2 * (2 * om v L 1) ^ 2 * (r₂ ^ 2 + r₂ ^ 2) = 2 * (om v L 1 * Js) := by
      rw [hr2]; field_simp; ring
    have e4 : α * L / 2 / 2 * (4 * om v L 1) ^ 2 * ((r₂ * Real.exp u) ^ 2 + (r₂ * Real.exp (-u)) ^ 2) =
        8 * (om v L 1 * Js) * Real.cosh (2 * u) := by
      rw [show (r₂ * Real.exp u) ^ 2 + (r₂ * Real.exp (-u)) ^ 2 =
        r₂ ^ 2 * (Real.exp u ^ 2 + Real.exp (-u) ^ 2) by ring, hc, hr2]
      field_simp; ring
    linear_combination e1 + e2 + e4
  · rw [key]
    have hA : 0 ≤ Real.arcosh (9 / 8) := Real.arcosh_nonneg (by norm_num)
    constructor
    · intro h
      have h2 : Real.cosh |2 * u| = Real.cosh (Real.arcosh (9 / 8)) := by
        rw [Real.cosh_abs, h, Real.cosh_arcosh (by norm_num)]
      have : |2 * u| = Real.arcosh (9 / 8) := by
        have := congrArg Real.arcosh h2
        rwa [Real.arcosh_cosh (abs_nonneg _), Real.arcosh_cosh hA] at this
      rw [abs_mul, abs_two] at this
      linarith
    · intro h
      rw [← Real.cosh_abs, abs_mul, abs_two, h, show 2 * (Real.arcosh (9 / 8) / 2) = Real.arcosh (9 / 8) by ring,
        Real.cosh_arcosh (by norm_num)]
  · have hA : 0 ≤ Real.arcosh (9 / 8) := Real.arcosh_nonneg (by norm_num)
    have hc9 : Real.cosh (Real.arcosh (9 / 8)) = 9 / 8 := Real.cosh_arcosh (by norm_num)
    have lo : (49493291 / 10 ^ 8 : ℝ) < Real.arcosh (9 / 8) := by
      have := cosh_lo
      rw [← hc9, Real.cosh_lt_cosh, abs_of_pos (by norm_num), abs_of_nonneg hA] at this
      exact this
    have hi : Real.arcosh (9 / 8) < 49493293 / 10 ^ 8 := by
      have := cosh_hi
      rw [← hc9, Real.cosh_lt_cosh, abs_of_nonneg hA,
        abs_of_pos (by norm_num : (0:ℝ) < 49493293 / 10 ^ 8)] at this
      exact this
    rw [abs_lt]; constructor <;> linarith
