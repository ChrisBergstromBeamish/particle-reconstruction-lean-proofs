import Mathlib
import Patterns.Analysis.IVP
import Patterns.Analysis.Spin

/-!
# Pilot.MA.Shared: the shared steps of track MA (decomposition pilot, 29 November 2026)

Mathematics only.  Each section is one step that several of agent B's goals use, written once
(the author, `msg_810`).  Nothing here is a premise; nothing here mentions a physical quantity.

* **Uniqueness** (`harmField`, `global_solution`): a solution of `X'' = -lam X` on a closed interval
  agrees with the global solution of the same initial data (mathlib's Gronwall uniqueness through the
  certified `IVP.solution_unique`).  Used by `dirichlet_spectrum_interval_goal` and, through
  `IVP.gc_stroke_unique`, by the split of `tidal_stroke_goal`.
* **Parseval with derivative** (`parseval_cont`, `coeff_deriv`, `coeff_add`, `coeff_two_pi`,
  `energy_hasSum`, the twist `tw`): mathlib's `hasSum_sq_fourierCoeffOn` on an interval and the
  coefficients of a derivative of a function with equal end values.  Used by the three modal
  identifications (circle, twisted loop, interval).
* **Hopf Beta integrals** (`T`, `B`): `2∫₀^{π/2}(sin²η)^i(cos²η)^j sin η cos η dη = i!j!/(i+j+1)!`.
* **The coupled-action profiles** (`Lr`, `sr`) of `inertia_centre_vector_goal`.
* **The branch map** `Gbr η z = z / cos(η z)` of `stationary_branch_exists_goal`.
* **The stroke sequence** `bq` (the G397 recurrence in exact rationals) and the cosine moment
  coefficient `cmom`.
* **A sharper Lipschitz constant** `5/4` for the certified pulse field.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped NNReal

namespace Pilot.MA.Shared

/-! ## Uniqueness on a closed interval -/

/-- The linear field `(u, w) ↦ (w, -lam u)` as a continuous linear map. -/
noncomputable def harmField (lam : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-lam • ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma harmField_apply (lam : ℝ) (v : ℝ × ℝ) : harmField lam v = (v.2, -lam * v.1) := by
  simp [harmField]

/-- A global solution of `Y'' = -lam Y` with `Y 0 = 0`, `Y' 0 = c`, for every real `lam`. -/
lemma global_solution (lam c : ℝ) : ∃ Y Y' : ℝ → ℝ, Y 0 = 0 ∧ Y' 0 = c ∧
    (∀ x, HasDerivAt Y (Y' x) x) ∧ (∀ x, HasDerivAt Y' (-lam * Y x) x) := by
  rcases lt_trichotomy lam 0 with h | h | h
  · obtain ⟨k, hk0, hk2⟩ : ∃ k : ℝ, 0 < k ∧ lam = -k ^ 2 :=
      ⟨Real.sqrt (-lam), Real.sqrt_pos.2 (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring⟩
    subst hk2
    refine ⟨fun x => c / k * Real.sinh (k * x), fun x => c * Real.cosh (k * x), by simp, by simp,
      fun x => ?_, fun x => ?_⟩
    · have := ((hasDerivAt_id' x).const_mul k).sinh.const_mul (c / k)
      convert this using 1; field_simp
    · have := ((hasDerivAt_id' x).const_mul k).cosh.const_mul c
      convert this using 1; field_simp
  · subst h
    refine ⟨fun x => c * x, fun _ => c, by simp, rfl, fun x => ?_, fun x => ?_⟩
    · simpa using (hasDerivAt_id x).const_mul c
    · simpa using hasDerivAt_const x c
  · obtain ⟨k, hk0, hk2⟩ : ∃ k : ℝ, 0 < k ∧ lam = k ^ 2 :=
      ⟨Real.sqrt lam, Real.sqrt_pos.2 h, by rw [Real.sq_sqrt h.le]⟩
    subst hk2
    refine ⟨fun x => c / k * Real.sin (k * x), fun x => c * Real.cos (k * x), by simp, by simp,
      fun x => ?_, fun x => ?_⟩
    · have := ((hasDerivAt_id' x).const_mul k).sin.const_mul (c / k)
      convert this using 1; field_simp
    · have := ((hasDerivAt_id' x).const_mul k).cos.const_mul c
      convert this using 1; field_simp

/-! ## Parseval with derivative on an interval -/

/-- A function bounded and almost-everywhere strongly measurable on `(a, b]` is in `L²` there. -/
lemma memLp_two_of_bound {a b : ℝ} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc a b))) (C : ℝ)
    (hC : ∀ x ∈ Ioc a b, ‖f x‖ ≤ C) : MemLp f 2 (volume.restrict (Ioc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  exact MemLp.of_bound hf C ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hC))

/-- **Parseval** for a continuous function on `[a, b]` (mathlib's `hasSum_sq_fourierCoeffOn`). -/
lemma parseval_cont {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun n : ℤ => ‖fourierCoeffOn hab f n‖ ^ 2) ((b - a)⁻¹ * ∫ x in a..b, ‖f x‖ ^ 2) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc a b))
  have := hasSum_sq_fourierCoeffOn hab (memLp_two_of_bound hf.aestronglyMeasurable C
    (fun x hx => hC x (Ioc_subset_Icc_self hx)))
  simpa [smul_eq_mul] using this

/-- **The coefficients of a derivative.**  For `f` with `f b = f a`, the coefficients of `f'` are
`2πin/(b − a)` times those of `f` (mathlib's `fourierCoeffOn_of_hasDerivAt`; `n = 0` by the
fundamental theorem of calculus). -/
lemma coeff_deriv {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hper : f b = f a) (n : ℤ) :
    fourierCoeffOn hab f' n =
      (2 * π * Complex.I * n / ((b - a : ℝ) : ℂ)) * fourierCoeffOn hab f n := by
  by_cases hn : n = 0
  · subst hn
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, Int.cast_zero, mul_zero, zero_div, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hf'.intervalIntegrable _ _), hper, sub_self, smul_zero]
  · rw [fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => hf x) (hf'.intervalIntegrable _ _), hper,
      sub_self, mul_zero, zero_sub]
    have hba : (b : ℂ) - a ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact_mod_cast (sub_pos.2 hab).ne'
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp

/-- Additivity of the coefficients of continuous functions. -/
lemma coeff_add {a b : ℝ} (hab : a < b) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (n : ℤ) : fourierCoeffOn hab (fun x => f x + g x) n =
      fourierCoeffOn hab f n + fourierCoeffOn hab g n := by
  simp only [fourierCoeffOn_eq_integral, smul_add]
  rw [intervalIntegral.integral_add, smul_add]
  · exact (((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).smul
      hf).intervalIntegrable _ _
  · exact (((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).smul
      hg).intervalIntegrable _ _

/-- The coefficient on `[0, 2π]` in the exponential form of the goals. -/
lemma coeff_two_pi (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos f n = ((1 / (2 * π) : ℝ) : ℂ) * ∫ θ in (0:ℝ)..(2 * π),
      f θ * Complex.exp ((((-((n:ℝ) * θ)) : ℝ) : ℂ) * Complex.I) := by
  rw [fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul]
  congr 1
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  simp only [fourier_coe_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- **The energy sum**: Parseval for the velocity plus `ν²` times Parseval for the derivative. -/
lemma energy_hasSum {ι : Type*} {A D w : ι → ℝ} {IA ID c ν : ℝ} (hA : HasSum A IA)
    (hD : HasSum (fun i => w i * D i) ID) :
    HasSum (fun i => c * (A i + ν ^ 2 * (w i * D i))) (c * (IA + ν ^ 2 * ID)) :=
  (hA.add (hD.mul_left (ν ^ 2))).mul_left c

lemma norm_ofReal_sq (x : ℝ) : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The half-turn twist `e^{-iθ/2}` (C331: multiplication by it gives the circle problem). -/
noncomputable def tw (θ : ℝ) : ℂ := Complex.exp ((((-(θ / 2)) : ℝ) : ℂ) * Complex.I)

@[fun_prop] lemma tw_cont : Continuous tw := by unfold tw; fun_prop

lemma tw_norm (θ : ℝ) : ‖tw θ‖ = 1 := by unfold tw; exact Complex.norm_exp_ofReal_mul_I _

lemma tw_hasDerivAt (θ : ℝ) : HasDerivAt tw (tw θ * (-(Complex.I / 2))) θ := by
  unfold tw
  have h1 : HasDerivAt (fun θ : ℝ => (((-(θ / 2)) : ℝ) : ℂ)) (((-(1 / 2)) : ℝ) : ℂ) θ :=
    ((hasDerivAt_id' θ).div_const 2).neg.ofReal_comp
  refine (h1.mul_const Complex.I).cexp.congr_deriv ?_
  push_cast; ring

/-- The half-integral coefficients of the twisted loop are the circle coefficients of `tw · w`. -/
lemma coeff_twist (w : ℝ → ℂ) (m : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ => tw θ * w θ) m = ((1 / (2 * π) : ℝ) : ℂ) *
      ∫ θ in (0:ℝ)..(2 * π), w θ * Complex.exp (((-(((m:ℝ) + 1 / 2) * θ) : ℝ) : ℂ) * Complex.I) := by
  rw [coeff_two_pi]
  refine congrArg (fun z => ((1 / (2 * π) : ℝ) : ℂ) * z)
    (intervalIntegral.integral_congr (fun θ _ => ?_))
  simp only [tw]
  rw [mul_comm (Complex.exp _) (w θ), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-! ## Hopf Beta integrals -/

/-- The Hopf-coordinate integrand `T i j = (sin²η)^i (cos²η)^j sin η cos η`. -/
noncomputable def T (i j : ℕ) (η : ℝ) : ℝ :=
  (Real.sin η ^ 2) ^ i * (Real.cos η ^ 2) ^ j * (Real.sin η * Real.cos η)

/-- The Beta values `B i j = i! j!/(i+j+1)!`. -/
noncomputable def B (i j : ℕ) : ℝ := (i.factorial * j.factorial : ℝ) / (i + j + 1).factorial

lemma B_succ_left (i j : ℕ) : B (i + 1) j = (i + 1) / (i + j + 2) * B i j := by
  unfold B
  rw [Nat.factorial_succ i, show i + 1 + j + 1 = (i + j + 1) + 1 by ring,
    Nat.factorial_succ (i + j + 1)]
  push_cast
  have h1 : ((i + j + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma B_succ_right (i j : ℕ) : B i (j + 1) = (j + 1) / (i + j + 2) * B i j := by
  unfold B
  rw [Nat.factorial_succ j, show i + (j + 1) + 1 = (i + j + 1) + 1 by ring,
    Nat.factorial_succ (i + j + 1)]
  push_cast
  have h1 : ((i + j + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- `∫₀^{π/2} T i j = B i j / 2`: the substitution `t = cos²η` and the certified
`Spin.beta_integral`. -/
lemma T_val (i j : ℕ) : ∫ η in (0:ℝ)..(π / 2), T i j η = B i j / 2 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 2)
    (g := fun t => t ^ j * (1 - t) ^ i) (f := fun η => Real.cos η ^ 2)
    (f' := fun η => -(2 * Real.cos η * Real.sin η))
    (fun x _ => by
      have := (Real.hasDerivAt_cos x).pow 2
      convert this using 1
      norm_num)
    (Continuous.continuousOn (by fun_prop)) (by fun_prop)
  simp only [Real.cos_zero, Real.cos_pi_div_two, one_pow,
    zero_pow (two_ne_zero)] at hsub
  have e : ∫ η in (0:ℝ)..(π / 2), T i j η = -(1 / 2) * ∫ η in (0:ℝ)..(π / 2),
        ((fun t => t ^ j * (1 - t) ^ i) ∘ fun η => Real.cos η ^ 2) η *
          -(2 * Real.cos η * Real.sin η) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext η
    simp only [Function.comp, T]
    rw [show 1 - Real.cos η ^ 2 = Real.sin η ^ 2 by rw [Real.sin_sq]]
    ring
  rw [e, hsub, intervalIntegral.integral_symm, Patterns.Analysis.Spin.beta_integral i j, B]
  ring

@[fun_prop] lemma T_cont (i j : ℕ) : Continuous (T i j) := by unfold T; fun_prop

/-- One step of linearity: `∫ (c T i j + f) = c B i j / 2 + ∫ f`. -/
lemma int_cT_add {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) (i j : ℕ) :
    ∫ η in (0:ℝ)..(π / 2), (c * T i j η + f η) =
      c * (B i j / 2) + ∫ η in (0:ℝ)..(π / 2), f η := by
  rw [intervalIntegral.integral_add (((T_cont i j).intervalIntegrable _ _).const_mul c)
    (hf.intervalIntegrable _ _), intervalIntegral.integral_const_mul, T_val]

/-! ## The coupled-action profiles (`inertia_centre_vector_goal`) -/

/-- `L(W) = Lr(‖W‖²)`. -/
noncomputable def Lr (κ ν T G C r : ℝ) : ℝ :=
  κ / 2 * (T / Real.sqrt (1 - r / C ^ 2) - Real.sqrt (1 - r / C ^ 2) * ν ^ 2 * G)

/-- `P(W) = sr(‖W‖²) • W`. -/
noncomputable def sr (κ ν T G C r : ℝ) : ℝ :=
  κ / 2 * (T / Real.sqrt (1 - r / C ^ 2) ^ 2 + ν ^ 2 * G) / (C ^ 2 * Real.sqrt (1 - r / C ^ 2))

lemma hasDerivAt_clock {C r : ℝ} (hC : 0 < C) (hr : r < C ^ 2) :
    HasDerivAt (fun r => Real.sqrt (1 - r / C ^ 2))
      (-(1 / C ^ 2) / (2 * Real.sqrt (1 - r / C ^ 2))) r := by
  have hu : 0 < 1 - r / C ^ 2 := by
    have : r / C ^ 2 < 1 := (div_lt_one (by positivity)).2 hr
    linarith
  have h1 : HasDerivAt (fun r => 1 - r / C ^ 2) (-(1 / C ^ 2)) r := by
    simpa using (hasDerivAt_id r).div_const (C ^ 2) |>.const_sub 1
  exact h1.sqrt hu.ne'

lemma hasDerivAt_Lr {κ ν T G C r : ℝ} (hC : 0 < C) (hr : r < C ^ 2) :
    HasDerivAt (Lr κ ν T G C) (κ / 2 * (T / Real.sqrt (1 - r / C ^ 2) ^ 2 + ν ^ 2 * G) /
      (2 * C ^ 2 * Real.sqrt (1 - r / C ^ 2))) r := by
  have hu : 0 < 1 - r / C ^ 2 := by
    have : r / C ^ 2 < 1 := (div_lt_one (by positivity)).2 hr
    linarith
  have hq : 0 < Real.sqrt (1 - r / C ^ 2) := Real.sqrt_pos.2 hu
  have hd := hasDerivAt_clock hC hr
  have h := (((hasDerivAt_const r T).div hd hq.ne').sub (hd.mul_const (ν ^ 2 * G))).const_mul
    (κ / 2)
  unfold Lr
  convert h using 1
  · funext r; simp only [Pi.div_apply, Pi.sub_apply]; ring
  · field_simp
    ring

/-! ## The branch map (`stationary_branch_exists_goal`) -/

/-- `Gbr η z = z / cos(η z)`: the stationary equation `a z + B₁ l η cos(η z) = 0` reads
`Gbr η z = -(B₁ η / a) l` wherever `cos(η z) ≠ 0`. -/
noncomputable def Gbr (η z : ℝ) : ℝ := z / Real.cos (η * z)

lemma Gbr_contDiffAt (η : ℝ) : ContDiffAt ℝ 1 (Gbr η) 0 := by
  unfold Gbr
  exact contDiffAt_id.div ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt)
    (by simp)

lemma Gbr_hasDerivAt (η : ℝ) : HasDerivAt (Gbr η) 1 0 := by
  unfold Gbr
  have h1 : HasDerivAt (fun z : ℝ => Real.cos (η * z)) (-Real.sin (η * 0) * η) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).const_mul η).cos
    simpa using this
  have := (hasDerivAt_id' (0:ℝ)).div h1 (by simp)
  convert this using 1
  simp

lemma Gbr_hasFDerivAt (η : ℝ) :
    HasFDerivAt (Gbr η) ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) 0 := by
  have := (Gbr_hasDerivAt η).hasFDerivAt
  convert this using 1
  ext; simp

/-! ## The stroke sequence (G397) in exact rationals -/

/-- One step of the G397 recurrence on the triple `(b_k, b_{k+1}, b_{k+2})`:
`b_{k+3} = -((5/4) b_{k+1} + b_k/2)/((k+2)(k+3))`. -/
def bnext (k : ℕ) (t : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (t.2.1, t.2.2, -((5 / 4) * t.2.1 + t.1 / 2) / (((k : ℚ) + 2) * ((k : ℚ) + 3)))

/-- The triples, from `b₀ = 1`, `b₁ = 0`, `b₂ = -(5/4) b₀ / 2 = -5/8`. -/
def btrip : ℕ → ℚ × ℚ × ℚ
  | 0 => (1, 0, -5 / 8)
  | k + 1 => bnext k (btrip k)

/-- The G397 coefficients `b_k` (`G.STROKE`, G396-398). -/
def bq (k : ℕ) : ℚ := (btrip k).1

lemma btrip_succ_fst (k : ℕ) : (btrip (k + 1)).1 = (btrip k).2.1 := rfl
lemma btrip_succ_snd (k : ℕ) : (btrip (k + 1)).2.1 = (btrip k).2.2 := rfl

lemma bq_zero : bq 0 = 1 := rfl
lemma bq_one : bq 1 = 0 := rfl
lemma bq_two : bq 2 = -5 / 8 := by decide +kernel

lemma bq_rec (k : ℕ) :
    bq (k + 3) = -((5 / 4) * bq (k + 1) + bq k / 2) / (((k : ℚ) + 2) * ((k : ℚ) + 3)) := rfl

/-- The real-valued sequence satisfies the hypotheses of `stroke_series_goal`. -/
lemma bR_hyps : ((bq 0 : ℚ) : ℝ) = 1 ∧ ((bq 1 : ℚ) : ℝ) = 0 ∧
    ((bq 2 : ℚ) : ℝ) = -(5 / 4 * ((bq 0 : ℚ) : ℝ)) / 2 ∧
    ∀ k : ℕ, ((bq (k + 3) : ℚ) : ℝ) = -((5 / 4) * ((bq (k + 1) : ℚ) : ℝ) + ((bq k : ℚ) : ℝ) / 2) /
      (((k:ℝ) + 2) * ((k:ℝ) + 3)) := by
  refine ⟨by simp [bq_zero], by simp [bq_one], by rw [bq_two, bq_zero]; push_cast; norm_num,
    fun k => ?_⟩
  rw [bq_rec]; push_cast; ring

/-- Partial sums `Σ_{k<n} b_k` and `Σ_{k<n} (k+1) b_{k+1}`. -/
def psum : ℕ → ℚ × ℚ
  | 0 => (0, 0)
  | n + 1 => ((psum n).1 + bq n, (psum n).2 + ((n : ℚ) + 1) * bq (n + 1))

lemma psum_eq (n : ℕ) : ((psum n).1 : ℝ) = ∑ k ∈ Finset.range n, ((bq k : ℚ) : ℝ) ∧
    ((psum n).2 : ℝ) = ∑ k ∈ Finset.range n, ((k:ℝ) + 1) * ((bq (k + 1) : ℚ) : ℝ) := by
  induction n with
  | zero => simp [psum]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih.1, ← ih.2]
    simp [psum]

/-! ## The cosine moment coefficient (`Q.MOM`, Q337) -/

/-- `c_{nm} = ∫₀ᴸ cos(2kπξ/L) sin(nπξ/L) sin(mπξ/L) dξ`. -/
noncomputable def cmom (L : ℝ) (k n m : ℕ) : ℝ :=
  ∫ ξ in (0:ℝ)..L, Real.cos (2 * k * π * ξ / L) *
    (Real.sin (n * π / L * ξ) * Real.sin (m * π / L * ξ))

/-! ## A sharper Lipschitz constant for the pulse field -/

lemma pulseB_le : |Patterns.Analysis.IVP.pulseB| ≤ 1 / 4 := by
  have h3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rw [Patterns.Analysis.IVP.pulseB, abs_of_nonneg (by positivity)]
  linarith

/-- The EQP6 pulse field is `5/4`-Lipschitz in the state (sup norm), since `|B| = √3/8 ≤ 1/4`. -/
lemma pulseField_lip (t : ℝ) :
    LipschitzWith (5 / 4) (Patterns.Analysis.IVP.pulseField Patterns.Analysis.IVP.pulseB t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  set B := Patterns.Analysis.IVP.pulseB
  have hB := pulseB_le
  have hz : |x.1 - y.1| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_left _ _
  have hp : |x.2.1 - y.2.1| ≤ dist x y := by
    rw [← Real.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hs2 : |Real.sin t ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
  have hs : |Real.sin (2 * t)| ≤ 1 := Real.abs_sin_le_one _
  have hc : |Real.cos x.1 - Real.cos y.1| ≤ dist x y := (Real.abs_cos_sub_cos_le _ _).trans hz
  have hsn : |Real.sin x.1 - Real.sin y.1| ≤ dist x y := (Real.abs_sin_sub_sin_le _ _).trans hz
  have hD : 0 ≤ dist x y := dist_nonneg
  have hK : ((5 / 4 : ℝ≥0) : ℝ) = 5 / 4 := by norm_num
  rw [hK, Prod.dist_eq, Prod.dist_eq]
  simp only [Patterns.Analysis.IVP.pulseField, Real.dist_eq]
  refine max_le ?_ (max_le ?_ ?_)
  · linarith
  · have e : -x.1 - B * Real.sin t ^ 2 * Real.cos x.1 - (-y.1 - B * Real.sin t ^ 2 * Real.cos y.1) =
        -(x.1 - y.1) - B * Real.sin t ^ 2 * (Real.cos x.1 - Real.cos y.1) := by ring
    rw [e]
    calc |-(x.1 - y.1) - B * Real.sin t ^ 2 * (Real.cos x.1 - Real.cos y.1)|
        ≤ |x.1 - y.1| + |B| * |Real.sin t ^ 2| * |Real.cos x.1 - Real.cos y.1| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_neg, abs_mul, abs_mul]
      _ ≤ dist x y + 1 / 4 * 1 * dist x y := by
          gcongr
      _ = 5 / 4 * dist x y := by ring
  · have e : B * Real.sin (2 * t) * Real.sin x.1 - B * Real.sin (2 * t) * Real.sin y.1 =
        B * Real.sin (2 * t) * (Real.sin x.1 - Real.sin y.1) := by ring
    rw [e, abs_mul, abs_mul]
    calc |B| * |Real.sin (2 * t)| * |Real.sin x.1 - Real.sin y.1| ≤ 1 / 4 * 1 * dist x y := by
          gcongr
      _ ≤ 5 / 4 * dist x y := by nlinarith

end Pilot.MA.Shared
