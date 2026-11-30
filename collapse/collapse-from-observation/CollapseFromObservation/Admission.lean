import CollapseFromObservation.Basic

set_option linter.style.header false

/-!
# The Granularity's test of a complete packet: the whole-turn return

The author, 7 November 2026 (HINT): "Granularity comes from geometry. We already discussed this.
You can check this. It's the admissable standing waves."

II-granularity, "Which spin packets pass the phase comparison" (GT G17–G21). On the orientation
sphere of one spin packet at action `Q`, the action tensor is `(Q/2) sin θ dθ ∧ dφ`, and its
integral over the sphere is `2πQ` (G17). C-LIFT (UNTRACED) specifies a circle-valued comparison of
curvature `G_Q / s_*` for complete packets, and C-DOMAIN (UNTRACED) the families tested. The
transition between the two charts is `t(φ) = exp(i (Q/s_*) φ)` (G18–G19), and it returns after one
circuit exactly when `exp(2πi Q/s_*) = 1`, that is when `Q = n s_*` with `n` an integer (G20).

This module proves the mathematics of G17 and G19–G20. Which waves are complete packets, so that
the test applies to them, is the premise C-LIFT/C-DOMAIN (UNTRACED); the modules `Bridge` and
`Targets` say where that premise is used.
-/

open Real Complex intervalIntegral

namespace CollapseFromObservation

/-- **G17.** The integral of the action tensor `(Q/2) sin θ` over the orientation sphere is
`2πQ`. Mathematics. -/
theorem sphere_period (Q : ℝ) :
    (∫ _ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, Q / 2 * Real.sin θ) = 2 * π * Q := by
  simp only [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **G18–G19.** The transition between the two charts after the angle `φ`. -/
noncomputable def transition (s Q φ : ℝ) : ℂ := Complex.exp (((Q / s) * φ : ℝ) * Complex.I)

/-- One circuit multiplies the transition by `exp(2πi Q/s)`. Mathematics. -/
theorem transition_circuit (s Q φ : ℝ) :
    transition s Q (φ + 2 * π) =
      transition s Q φ * Complex.exp (((Q / s) * (2 * π) : ℝ) * Complex.I) := by
  unfold transition
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The whole-turn test (G20).** The transition returns after one circuit. -/
def WholeTurn (s Q : ℝ) : Prop := Complex.exp (((Q / s) * (2 * π) : ℝ) * Complex.I) = 1

/-- **G20.** For a unit `s ≠ 0`, the whole-turn test passes exactly when `Q = n s` with `n` an
integer. Mathematics. -/
theorem wholeTurn_iff {s Q : ℝ} (hs : s ≠ 0) : WholeTurn s Q ↔ ∃ n : ℤ, Q = n * s := by
  unfold WholeTurn
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * (π : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : ((Q / s : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ hpi
      rw [← hn]
      push_cast
      ring
    have h2 : Q / s = (n : ℝ) := by exact_mod_cast h1
    field_simp at h2
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have : ((n : ℝ) * s / s) = n := by field_simp
    rw [this]
    push_cast
    ring

/-- **G20 with a nonnegative action.** For a unit `s > 0` and `Q ≥ 0`, the test passes exactly
when `Q` is a natural number of units. Mathematics. -/
theorem wholeTurn_iff_nat {s Q : ℝ} (hs : 0 < s) (hQ : 0 ≤ Q) :
    WholeTurn s Q ↔ ∃ n : ℕ, Q = n * s := by
  rw [wholeTurn_iff (ne_of_gt hs)]
  constructor
  · rintro ⟨n, hn⟩
    have hn0 : 0 ≤ n := by
      by_contra hneg
      push Not at hneg
      have : (n : ℝ) < 0 := by exact_mod_cast hneg
      have : (n : ℝ) * s < 0 := mul_neg_of_neg_of_pos this hs
      linarith
    refine ⟨n.toNat, ?_⟩
    rw [hn]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn0).symm
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; norm_cast⟩

/-- **G21.** A wave that passes with positive action has at least one unit. Mathematics. -/
theorem wholeTurn_pos_ge {s Q : ℝ} (hs : 0 < s) (hQ : 0 < Q) (h : WholeTurn s Q) : s ≤ Q := by
  obtain ⟨n, hn⟩ := (wholeTurn_iff_nat hs hQ.le).mp h
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp at hn; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    nlinarith

end CollapseFromObservation
