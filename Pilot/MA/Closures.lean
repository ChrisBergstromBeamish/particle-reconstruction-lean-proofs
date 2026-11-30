import Mathlib
import Patterns.Analysis.Targets
import Patterns.Analysis.Spectra
import Patterns.Analysis.IVP
import Pilot.MA.Shared
import Pilot.MA.Leaves

/-!
# Pilot.MA.Closures: the goals of agent B closed in track MA (decomposition pilot, 29 November 2026)

Each `Pilot.Closed.<goal>_closed` states the frozen definition `Patterns.Analysis.Targets.<goal>` by
name, so Lean enforces the statement, and has no hypothesis: the six closures are mathematics on
the definitions the goals state.  Their physical reading is conditional on the premises built into
those definitions, at the labels of contract B2 (listed in `reports/pilot/MA/REPORT.md`).

`Pilot.Proof.MA.<leaf>` proves a leaf of kind M without hypotheses.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open Pilot.MA.Shared

namespace Pilot.Closed

/-- `Q.SPECT`, Q254 (and F416): the fixed-end spectrum for eigenfunctions given only on `[0, L]`.
The interval solution agrees on `[0, L]` with the global solution of the same data at `0`
(shared uniqueness step), to which the certified `Spectra.dirichlet_spectrum` applies. -/
theorem dirichlet_spectrum_interval_goal_closed :
    Patterns.Analysis.Targets.dirichlet_spectrum_interval_goal := by
  intro L lam hL X X' hX hX' h0 hL0 hne
  obtain ⟨Y, Y', hY0, hY'0, hY, hY'⟩ := global_solution lam (X' 0)
  have hlip : ∀ t : ℝ, LipschitzWith ‖harmField lam‖₊ (fun v => harmField lam v) :=
    fun _ => (harmField lam).lipschitzWith
  have hXs : ∀ x ∈ Icc 0 L, HasDerivWithinAt (fun x => (X x, X' x))
      ((fun _ v => harmField lam v) x (X x, X' x)) (Icc 0 L) x := by
    intro x hx
    beta_reduce; rw [harmField_apply]
    exact (hX x hx).prodMk (hX' x hx)
  have hYs : ∀ x ∈ Icc 0 L, HasDerivWithinAt (fun x => (Y x, Y' x))
      ((fun _ v => harmField lam v) x (Y x, Y' x)) (Icc 0 L) x := by
    intro x _
    beta_reduce; rw [harmField_apply]
    exact ((hY x).prodMk (hY' x)).hasDerivWithinAt
  have heq := Patterns.Analysis.IVP.solution_unique hlip hXs hYs (by simp [h0, hY0, hY'0])
  have hXY : ∀ x ∈ Icc 0 L, X x = Y x := fun x hx => (Prod.ext_iff.1 (heq hx)).1
  have hLm : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  obtain ⟨n, hn, hlam, hform⟩ := Patterns.Analysis.Spectra.dirichlet_spectrum hL hY hY' hY0
    (by rw [← hXY L hLm, hL0]) (by
      obtain ⟨x, hx, hxne⟩ := hne
      exact ⟨x, hx, by rw [← hXY x hx]; exact hxne⟩)
  refine ⟨n, hn, hlam, Y' 0 / (n * π / L), fun x hx => ?_⟩
  rw [hXY x hx, hform x]

/-- `I.CENTRE`, I324-330; D2 `inertia_centre` in vector form: the gradient of the coupled action
is `P = e V/(C² q)` and `∂P/∂V|₀ = (e(0)/C²) Id`, by the chain rule through `‖W‖²`. -/
theorem inertia_centre_vector_goal_closed :
    Patterns.Analysis.Targets.inertia_centre_vector_goal := by
  intro κ ν T G C hC V hV
  dsimp only
  have hV2 : ‖V‖ ^ 2 < C ^ 2 := by
    have := norm_nonneg V
    nlinarith
  constructor
  · have h := (hasDerivAt_Lr (κ := κ) (ν := ν) (T := T) (G := G) hC hV2).comp_hasFDerivAt V
      (hasStrictFDerivAt_norm_sq V).hasFDerivAt
    refine h.congr_fderiv ?_
    ext w
    simp
    field_simp
  · have hC2 : (0:ℝ) < C ^ 2 := by positivity
    have hq0 := hasDerivAt_clock hC hC2
    have hdiff : DifferentiableAt ℝ (sr κ ν T G C) 0 := by
      have h2 := hq0.pow 2
      have h3 := (hasDerivAt_const (0:ℝ) T).div h2 (by simp)
      have h4 := (h3.add_const (ν ^ 2 * G)).const_mul (κ / 2)
      have h5 := hq0.const_mul (C ^ 2)
      have h6 := h4.div h5 (by simp; exact hC.ne')
      have e : sr κ ν T G C = fun r => κ / 2 * (T / Real.sqrt (1 - r / C ^ 2) ^ 2 + ν ^ 2 * G) /
          (C ^ 2 * Real.sqrt (1 - r / C ^ 2)) := rfl
      rw [e]; exact h6.differentiableAt
    have hc := hdiff.hasDerivAt.comp_hasFDerivAt_of_eq (0 : EuclideanSpace ℝ (Fin 3))
      (hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 3))).hasFDerivAt (by simp)
    have h := hc.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3)))
    refine h.congr_fderiv ?_
    ext w
    simp [sr]

/-- `S.CHART`, S309-315; D2 `spin_axis_witness`: the Hopf-coordinate gradient integral of the
normalised highest-weight channel, `2∫₀^{π/2}(...) sin η cos η dη = ℓ(ℓ+2) p! q!/(ℓ+1)!`, by the
four cases `p, q = 0` or positive and the shared Beta integrals `T i j`. -/
theorem spin_axis_witness_goal_closed : Patterns.Analysis.Targets.spin_axis_witness_goal := by
  intro p q
  rw [mul_div_assoc, show ((p.factorial : ℝ) * q.factorial) / (p + q + 1).factorial = B p q from rfl]
  rcases p with _ | a <;> rcases q with _ | b
  · simp
  · rw [intervalIntegral.integral_congr (g := fun η => ((b:ℝ) + 1) ^ 2 * T 1 b η +
        (((b:ℝ) + 1) ^ 2 * T 0 b η + 0)) (fun η _ => by
          simp only [T, Nat.add_sub_cancel, Nat.zero_sub, mul_zero, pow_zero,
            show 2 * (b + 1) - 2 = 2 * b by omega]
          push_cast; ring)]
    rw [int_cT_add (by fun_prop), int_cT_add (by fun_prop)]
    rw [B_succ_left, B_succ_right]
    simp only [intervalIntegral.integral_zero, add_zero, zero_add]
    push_cast
    have h1 : (b:ℝ) + 2 ≠ 0 := by positivity
    have h2 : (0:ℝ) + b + 2 ≠ 0 := by positivity
    field_simp
    ring
  · rw [intervalIntegral.integral_congr (g := fun η => ((a:ℝ) + 1) ^ 2 * T a 1 η +
        (((a:ℝ) + 1) ^ 2 * T a 0 η + 0)) (fun η _ => by
          simp only [T, Nat.add_sub_cancel, Nat.zero_sub, mul_zero, pow_zero,
            show 2 * (a + 1) - 2 = 2 * a by omega]
          push_cast; ring)]
    rw [int_cT_add (by fun_prop), int_cT_add (by fun_prop)]
    rw [B_succ_left, B_succ_right]
    simp only [intervalIntegral.integral_zero, add_zero]
    push_cast
    field_simp
    ring
  · rw [intervalIntegral.integral_congr (g := fun η => ((a:ℝ) + 1) ^ 2 * T a (b + 2) η +
        ((-(2 * ((a:ℝ) + 1) * ((b:ℝ) + 1))) * T (a + 1) (b + 1) η +
        (((b:ℝ) + 1) ^ 2 * T (a + 2) b η + (((b:ℝ) + 1) ^ 2 * T (a + 1) b η +
        (((a:ℝ) + 1) ^ 2 * T a (b + 1) η + 0))))) (fun η _ => by
          simp only [T, Nat.add_sub_cancel, show 2 * (a + 1) - 2 = 2 * a by omega,
            show 2 * (b + 1) - 2 = 2 * b by omega]
          push_cast; ring)]
    rw [int_cT_add (by fun_prop), int_cT_add (by fun_prop), int_cT_add (by fun_prop),
      int_cT_add (by fun_prop), int_cT_add (by fun_prop)]
    simp only [intervalIntegral.integral_zero, add_zero]
    repeat rw [B_succ_left]
    repeat rw [B_succ_right]
    push_cast
    field_simp
    ring

/-- `E.MIN`, E362-370 (D2 note on `ECStationaryBranch`): a differentiable local stationary branch
through `(0, 0)`, by the inverse function theorem for the branch map `z ↦ z/cos(ηz)` (mathlib's
`ContDiffAt.localInverse`), whose derivative at `0` is `1`. -/
theorem stationary_branch_exists_goal_closed :
    Patterns.Analysis.Targets.stationary_branch_exists_goal := by
  intro κ ω B₁ η ha
  set a := κ * ω ^ 2 with ha_def
  set c : ℝ := -(B₁ * η) / a with hc
  have hcd := Gbr_contDiffAt η
  have hfd := Gbr_hasFDerivAt η
  have hstrict := hcd.hasStrictFDerivAt hfd one_ne_zero
  set φ := hcd.localInverse hfd one_ne_zero with hφ
  have hG0 : Gbr η 0 = 0 := by simp [Gbr]
  have hφ0 : φ 0 = 0 := by
    have := hcd.localInverse_apply_image hfd one_ne_zero
    rwa [hG0] at this
  have hφcd : ContDiffAt ℝ 1 φ 0 := by
    have := hcd.to_localInverse hfd one_ne_zero
    rwa [hG0] at this
  have e1 : ∀ᶠ y in 𝓝 (0:ℝ), Gbr η (φ y) = y := by
    have := hstrict.eventually_right_inverse
    rwa [hG0] at this
  have e2 : ∀ᶠ y in 𝓝 (0:ℝ), ContDiffAt ℝ 1 φ y := hφcd.eventually (by simp)
  have e3 : ∀ᶠ y in 𝓝 (0:ℝ), Real.cos (η * φ y) ≠ 0 := by
    have hcont : ContinuousAt (fun y => Real.cos (η * φ y)) 0 :=
      (Real.continuous_cos.continuousAt).comp ((continuousAt_const.mul (hφcd.continuousAt)))
    have h1 : Real.cos (η * φ 0) ≠ 0 := by simp [hφ0]
    exact hcont.eventually_ne h1
  have hlin : Tendsto (fun l : ℝ => c * l) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_id).tendsto' 0 0 (by simp)
  have hall : ∀ᶠ l in 𝓝 (0:ℝ), Gbr η (φ (c * l)) = c * l ∧ ContDiffAt ℝ 1 φ (c * l) ∧
      Real.cos (η * φ (c * l)) ≠ 0 :=
    hlin.eventually (e1.and (e2.and e3))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  refine ⟨ε, hε, fun l => φ (c * l), fun l => deriv φ (c * l) * c, by simp [hφ0], ?_, ?_⟩
  · intro l hl
    obtain ⟨_, h2, _⟩ := hball l hl
    have hd := (h2.differentiableAt one_ne_zero).hasDerivAt
    exact hd.comp l ((hasDerivAt_id' l).const_mul c |>.congr_deriv (by ring))
  · intro l hl
    obtain ⟨h1, _, h3⟩ := hball l hl
    unfold Gbr at h1
    have hz : φ (c * l) = c * l * Real.cos (η * φ (c * l)) := (div_eq_iff h3).1 h1
    beta_reduce
    have hac : a * c = -(B₁ * η) := by rw [hc]; field_simp
    have key : a * φ (c * l) + B₁ * l * η * Real.cos (η * φ (c * l)) =
        (a * c + B₁ * η) * l * Real.cos (η * φ (c * l)) := by linear_combination a * hz
    rw [key, hac]; ring

/-- `W.TRACE.QCFIGE` for the inertia circle, I309-322: the energy of periodic `C¹` data equals
its circle mode sum (shared Parseval-with-derivative step on `[0, 2π]`). -/
theorem inertia_modal_identification_goal_closed :
    Patterns.Analysis.Targets.inertia_modal_identification_goal := by
  intro κ ν u₀ u₀' u₁ hu₀ hu₀' hu₁ hp₀ _
  have h2 := Real.two_pi_pos
  have hA := parseval_cont h2 (f := fun θ => (u₁ θ : ℂ)) (by fun_prop)
  have hB := parseval_cont h2 (f := fun θ => (u₀' θ : ℂ)) (by fun_prop)
  have hd := coeff_deriv h2 (f := fun θ => (u₀ θ : ℂ)) (f' := fun θ => (u₀' θ : ℂ))
    (fun x => (hu₀ x).ofReal_comp) (by fun_prop) (by
      have := hp₀ 0; simp only [zero_add] at this; simp [this])
  have hB' : HasSum (fun n : ℤ => (n:ℝ) ^ 2 * ‖fourierCoeffOn h2 (fun θ => (u₀ θ : ℂ)) n‖ ^ 2)
      ((2 * π - 0)⁻¹ * ∫ θ in (0:ℝ)..(2 * π), ‖(u₀' θ : ℂ)‖ ^ 2) := by
    convert hB using 2 with n
    rw [hd n, norm_mul, mul_pow]
    congr 1
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [sub_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (2 * π * Complex.I * n / (2 * π) : ℂ) = Complex.I * n by field_simp]
    simp
  have h := energy_hasSum (c := κ / 2) (ν := ν) hA hB'
  convert h using 1
  · funext n
    rw [coeff_two_pi, coeff_two_pi]
    ring
  · simp only [norm_ofReal_sq, sub_zero]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ => u₁ θ ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ => ν ^ 2 * u₀' θ ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    ring

/-- `W.TRACE.QCFIGE` for the twisted loop, C321, C331, C384: the energy of twisted `C¹` data
equals its half-integral mode sum (multiplication by `e^{-iθ/2}`, C331, then the shared
Parseval-with-derivative step on `[0, 2π]`). -/
theorem colour_fibre_function_space_goal_closed :
    Patterns.Analysis.Targets.colour_fibre_function_space_goal := by
  intro Mc ν w₀ w₀' w₁ hw₀ hw₀' hw₁ ht₀ _
  have h2 := Real.two_pi_pos
  have hcw₀ : Continuous w₀ := continuous_iff_continuousAt.2 fun θ => (hw₀ θ).continuousAt
  have hA := parseval_cont h2 (f := fun θ => tw θ * w₁ θ) (by fun_prop)
  have hB := parseval_cont h2 (f := fun θ => tw θ * w₀' θ) (by fun_prop)
  have hF : ∀ θ, HasDerivAt (fun θ => tw θ * w₀ θ)
      (tw θ * w₀' θ + (-(Complex.I / 2)) * (tw θ * w₀ θ)) θ := fun θ => by
    have := (tw_hasDerivAt θ).mul (hw₀ θ)
    convert this using 1; ring
  have hper : tw (2 * π) * w₀ (2 * π) = tw 0 * w₀ 0 := by
    have h := ht₀ 0
    rw [zero_add] at h
    rw [h]
    simp only [tw]
    have : Complex.exp ((((-(2 * π / 2)) : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [show (-(2 * π / 2) : ℝ) = -π by ring]
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [this]; simp
  have hd := coeff_deriv h2 hF (by fun_prop) (by simpa using hper)
  have hd' : ∀ m : ℤ, fourierCoeffOn h2 (fun θ => tw θ * w₀' θ) m =
      Complex.I * ((m:ℂ) + 1 / 2) * fourierCoeffOn h2 (fun θ => tw θ * w₀ θ) m := by
    intro m
    have e1 := hd m
    rw [coeff_add h2 (by fun_prop) (by fun_prop), fourierCoeffOn.const_mul] at e1
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [sub_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (2 * π * Complex.I * m / (2 * π) : ℂ) = Complex.I * m by field_simp] at e1
    linear_combination e1
  have hB' : HasSum (fun m : ℤ => (((m:ℝ) + 1 / 2) ^ 2) *
      ‖fourierCoeffOn h2 (fun θ => tw θ * w₀ θ) m‖ ^ 2)
      ((2 * π - 0)⁻¹ * ∫ θ in (0:ℝ)..(2 * π), ‖tw θ * w₀' θ‖ ^ 2) := by
    convert hB using 2 with m
    rw [hd' m, norm_mul, mul_pow, norm_mul]
    congr 1
    have : ((m:ℂ) + 1 / 2) = (((m:ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul, sq_abs]
  have h := energy_hasSum (c := π * Mc) (ν := ν) hA hB'
  convert h using 1
  · funext m
    rw [coeff_twist, coeff_twist]
    ring
  · simp only [norm_mul, tw_norm, one_mul, sub_zero]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ => ‖w₁ θ‖ ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ => ν ^ 2 * ‖w₀' θ‖ ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    field_simp

end Pilot.Closed

namespace Pilot.Proof.MA

/-- The finite part of the stroke enclosure, by kernel computation in exact rationals. -/
theorem stroke_partial : Pilot.Leaf.MA.stroke_partial := by
  unfold Pilot.Leaf.MA.stroke_partial
  decide +kernel

end Pilot.Proof.MA
