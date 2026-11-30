import Mathlib
import Patterns.Analysis.Targets
import Patterns.Analysis.Spectra
import Patterns.Analysis.IVP
import Pilot.MA.Shared

/-!
# Pilot.MA.Leaves: the leaves of track MA (decomposition pilot, 29 November 2026)

Every leaf is a `def <id> : Prop`.  All leaves of this track are of kind **M** (plain mathematics):
each of agent B's twelve goals is a mathematical statement (its physical premises, where it has
any, are built into the definitions it states, at the labels of contract B2), and none of their
missing steps is a relationship between the model's variables or an observation.  Six goals are
closed outright (`Pilot.MA.Closures`); the other six are split (`Pilot.MA.Splits`) into the leaves
below.  The docstring of each leaf gives its kind, the goal it serves, its source and, for an open
leaf, the work it needs.
-/

open Set Real MeasureTheory intervalIntegral
open Pilot.MA.Shared

namespace Pilot.Leaf.MA

/-! ## `electric_modal_identification_goal` (`W.TRACE.QCFIGE` at Q243-273; F414) -/

/-- **Kind M.**  Completeness of the sine system on `[0, L]` (Parseval for the odd extension):
for continuous `g`, `Σ_{n≥0} (L/2) b_n² = ∫₀ᴸ g²` with `b_n = (2/L)∫₀ᴸ g sin((n+1)πx/L)`.
Serves `electric_modal_identification_goal` (the velocity part).  Source: Q245-273 (the sine
modes and their energy), contract B5 row `W.TRACE.QCFIGE`, E2 `M1`.  Work: the odd extension
`sign(x) g(|x|)` to `[-L, L]`, mathlib's `hasSum_sq_fourierCoeffOn` there (an `L²` function),
the coefficients by splitting `∫_{-L}^{L}` at `0` (`intervalIntegral.integral_comp_neg`), and
the transfer of the `ℤ`-indexed sum to `ℕ` (`HasSum.nat_add_neg`); about 120 lines. -/
def sine_parseval : Prop :=
  ∀ L : ℝ, 0 < L → ∀ g : ℝ → ℝ, Continuous g →
    HasSum (fun n : ℕ => L / 2 *
        ((2 / L) * ∫ x in (0:ℝ)..L, g x * Real.sin (((n:ℝ) + 1) * π * x / L)) ^ 2)
      (∫ x in (0:ℝ)..L, g x ^ 2)

/-- **Kind M.**  Completeness of the cosine system on `[0, L]` for a mean-zero function (Parseval
for the even extension `g(|x|)`): for continuous `g` with `∫₀ᴸ g = 0`,
`Σ_{n≥0} (L/2) A_n² = ∫₀ᴸ g²` with `A_n = (2/L)∫₀ᴸ g cos((n+1)πx/L)`.  Serves
`electric_modal_identification_goal` (the derivative part, `g = u₀'`).  Source: Q245-273,
contract B5 `W.TRACE.QCFIGE`, E2 `M1`.  Work: as `sine_parseval`, with the even extension, which
is continuous; about 100 lines, sharing the extension lemmas. -/
def cosine_parseval : Prop :=
  ∀ L : ℝ, 0 < L → ∀ g : ℝ → ℝ, Continuous g → ∫ x in (0:ℝ)..L, g x = 0 →
    HasSum (fun n : ℕ => L / 2 *
        ((2 / L) * ∫ x in (0:ℝ)..L, g x * Real.cos (((n:ℝ) + 1) * π * x / L)) ^ 2)
      (∫ x in (0:ℝ)..L, g x ^ 2)

/-! ## `signed_cosine_readout_finite_energy_goal` (`Q.MOM`, Q342) -/

/-- **Kind M.**  The interchange of the modal double series with the clock average on
finite-energy modal data: the period average of `α Σ_n Σ_m c_{nm} ε(X_n, Ẋ_m)` is
`α Σ_n Σ_m c_{nm} ⟨ε(X_n, Ẋ_m)⟩`.  Serves `signed_cosine_readout_finite_energy_goal`.  Source:
Q337-342, contract B5 row `Q.MOM` ("summability and continuity of the quadratic readings").
Work: (i) `c_{nm} = 0` unless `n, m ≥ 1` and `|n - m| = 2k` or `n + m = 2k` (product-to-sum and
`Spectra.integral_cos_cos_pi`), so each inner series has at most three terms; (ii) the bound
`|c_{nm}| ≤ L` and `|X_n| ≤ |a_n| + |d_n|`, `|Ẋ_m| ≤ ω_m(|a_m| + |d_m|)`, with
`ω_n ≥ ω₁` for `n ≥ 1`, give a summable bound uniform in `τ` from the hypothesis; (iii)
`intervalIntegral.hasSum_integral_of_dominated_convergence`.  About 200 lines. -/
def readout_interchange : Prop :=
  ∀ (α v L : ℝ), 0 < L → 0 < v → ∀ (a₁ a₂ d₁ d₂ : ℕ → ℝ),
    Summable (fun n : ℕ => ((n:ℝ) * π * v / L) ^ 2 * (a₁ n ^ 2 + a₂ n ^ 2 + d₁ n ^ 2 + d₂ n ^ 2)) →
    ∀ k : ℕ, 0 < k →
      Patterns.Analysis.Spectra.periodAverage v L (fun τ => α * ∑' n : ℕ, ∑' m : ℕ,
          cmom L k n m * Patterns.Analysis.Spectra.cross a₁ a₂ d₁ d₂ v L n m τ) =
        α * ∑' n : ℕ, ∑' m : ℕ, cmom L k n m *
          Patterns.Analysis.Spectra.periodAverage v L (Patterns.Analysis.Spectra.cross a₁ a₂ d₁ d₂ v L n m)

/-! ## `external_moment_bound_goal` (`G.PROFILE`, G427-431) -/

/-- **Kind M.**  Second-order Taylor theorem with the Lagrange-type remainder on `ℝ³`: for a `C³`
function with `‖D³f‖ ≤ M` everywhere,
`|f(X + ξ) − f(X) − Df(X)ξ − D²f(X)(ξ, ξ)/2| ≤ M‖ξ‖³/6`.  Serves `external_moment_bound_goal`
(the integration against `dU` with zero centroid is proved in the split).  Source: G430 ("The
remainder is bounded by `sup|∇³f|∫|ξ|³|dU|/(6f)`"), contract D2 `external_moment_bound`.  Work:
restrict to the segment `t ↦ X + tξ`; the second derivative of the restriction is
`D²f(X + tξ)(ξ, ξ)` (`iteratedFDeriv_two_apply`), whose derivative is bounded by `M‖ξ‖³`
(`norm_fderiv_iteratedFDeriv`); three applications of the mean value inequality
(`image_norm_le_of_norm_deriv_right_le_deriv_boundary`) give `M‖ξ‖³t³/6`.  About 150 lines. -/
def taylor3 : Prop :=
  ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (M : ℝ), ContDiff ℝ 3 f →
    (∀ y, ‖iteratedFDeriv ℝ 3 f y‖ ≤ M) → ∀ X ξ : EuclideanSpace ℝ (Fin 3),
      |f (X + ξ) - f X - fderiv ℝ f X ξ - 1 / 2 * iteratedFDeriv ℝ 2 f X ![ξ, ξ]| ≤
        M * ‖ξ‖ ^ 3 / 6

/-! ## `stroke_series_goal` (`G.STROKE`, G397-398) -/

/-- **Kind M.**  The majorant of the G397 coefficients: every sequence with `b₀ = 1`, `b₁ = 0`,
`b₂ = -(5/4)b₀/2` and the recurrence has `|b_k| ≤ 1/⌊k/3⌋!`.  Serves `stroke_series_goal`.
Source: G397-398, contract B5 `G.STROKE` ("A majorant tail on this interval gives the mathematical
error certificate").  Work: strong induction; the step needs `(7/4)(⌊k/3⌋ + 1) ≤ (k+2)(k+3)`;
about 40 lines. -/
def stroke_majorant : Prop :=
  ∀ b : ℕ → ℝ, b 0 = 1 → b 1 = 0 → b 2 = -(5 / 4 * b 0) / 2 →
    (∀ k : ℕ, b (k + 3) = -((5 / 4) * b (k + 1) + b k / 2) / (((k:ℝ) + 2) * ((k:ℝ) + 3))) →
    ∀ k : ℕ, |b k| ≤ 1 / ((k / 3).factorial : ℝ)

/-- **Kind M.**  `Σ_k (k+1)(k+2) x^k/⌊k/3⌋!` converges for every `x ≥ 0`.  Serves
`stroke_series_goal`.  Work: group the terms by `k mod 3` (`Nat.divModEquiv`), bound
`(m+1)(m+2) ≤ 2·3^m` and compare with `Real.summable_pow_div_factorial`; about 50 lines. -/
def majorant_summable : Prop :=
  ∀ x : ℝ, 0 ≤ x → Summable (fun k : ℕ => ((k:ℝ) + 1) * ((k:ℝ) + 2) * x ^ k / ((k / 3).factorial : ℝ))

/-- **Kind M.**  Termwise differentiation of an everywhere-convergent power series: if
`Σ (k+1)|c_{k+1}| R^k` converges for every `R ≥ 0`, then `s ↦ Σ c_k s^k` has derivative
`Σ (k+1)c_{k+1}s^k` at every `s`.  Serves `stroke_series_goal` (applied twice).  Work: mathlib's
`hasDerivAt_tsum_of_isPreconnected` on the ball of radius `|s| + 1` with the bound
`(k+1)|c_{k+1}|R^k`, and the index shift `tsum_eq_zero_add`; about 40 lines. -/
def power_series_deriv : Prop :=
  ∀ c : ℕ → ℝ, (∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ => ((k:ℝ) + 1) * |c (k + 1)| * R ^ k)) →
    ∀ s : ℝ, HasDerivAt (fun s => ∑' k : ℕ, c k * s ^ k) (∑' k : ℕ, ((k:ℝ) + 1) * c (k + 1) * s ^ k) s

/-! ## `tidal_stroke_goal` (`G.STROKE`, G396-400; contract E2 `M3`) -/

/-- **Kind M.**  The series solution of the stroke equation: the frozen goal `stroke_series_goal`
itself, used as the first enclosure lemma of `tidal_stroke_goal` (the shared step of the two
stroke goals; it is closed when `stroke_series_goal` is).  Source: G397-398. -/
def stroke_series : Prop := Patterns.Analysis.Targets.stroke_series_goal

/-- **Kind M.**  The tail of the series at `s = 1` beyond order 30, for the exact G397
coefficients `bq` (a registered construction): the displacement tail `Σ_{k≥30} b_k` and the
momentum tail `Σ_{k≥30} (k+1)b_{k+1}` converge, each with absolute value at most `10⁻²⁰`.  What
it must bound: the two tails; to what tolerance: `10⁻²⁰` (the printed digits leave a margin of
`1.0·10⁻¹³` on the momentum, so `10⁻²⁰` is ample).  The exact values are near `10⁻²⁴` and
`3·10⁻²³` (exact rational computation, not a proof).  Work: from the exact rationals
`b_30, b_31, b_32` (kernel computation as in `stroke_partial`), induction on the recurrence gives
`|b_k| ≤ A·8^{-k}` for `k ≥ 30` (the step needs `5q/4 + 1/2 ≤ q³(k+2)(k+3)` at `q = 1/8`); sum
the geometric tails; about 80 lines. -/
def stroke_tail : Prop :=
  ∃ t₀ t₁ : ℝ, HasSum (fun k : ℕ => ((bq (k + 30) : ℚ) : ℝ)) t₀ ∧ |t₀| ≤ 1 / 10 ^ 20 ∧
    HasSum (fun k : ℕ => (((k + 30 : ℕ) : ℝ) + 1) * ((bq (k + 30 + 1) : ℚ) : ℝ)) t₁ ∧
      |t₁| ≤ 1 / 10 ^ 20

/-- **Kind M.**  The finite part, in exact rational arithmetic: the order-30 partial sums of the
displacement and momentum series and the work `(p² + 7z²/4)/2 − 5/8` built from them lie within
`4·10⁻¹³`, `4.5·10⁻¹³` and `4·10⁻¹³` of the printed `0.374772244260`, `−1.153976177487`,
`0.163727964788` (G398).  Proved by kernel computation (`Pilot.Proof.MA.stroke_partial`). -/
def stroke_partial : Prop :=
  |(psum 30).1 - 374772244260 / 10 ^ 12| ≤ 4 / 10 ^ 13 ∧
    |(psum 30).2 - (-1153976177487) / 10 ^ 12| ≤ 45 / 10 ^ 14 ∧
    |(((psum 30).2) ^ 2 + 7 / 4 * ((psum 30).1) ^ 2) / 2 - 5 / 8 - 163727964788 / 10 ^ 12| ≤
      4 / 10 ^ 13

/-! ## `ec_pulse_endpoint_goal` (`E.PULSE`, E535-682; contract E2 `M3`) -/

/-- **Kind M.**  A validated approximate trajectory of the EQP6 pulse system on `[0, π]`: a
function `g` with `g(0) = 0`, a right derivative `g'` on `[0, π)`, the local residual
(defect) `‖g′ − F(t, g)‖ ≤ 10⁻¹⁵` in the sup norm of `(z, p, W)`, and endpoint values within
`4.5·10⁻¹³` of the printed `z = −0.286967010141`, `p = 0.001316359474`, `W = 0.041175898856`.
What it must bound: the defect on `[0, π)` (to `10⁻¹⁵`) and the endpoint (to `4.5·10⁻¹³`); the
split adds the propagated error, at most `(4/5)·10⁻¹⁵·(e^{5π/4} − 1) < 4.4·10⁻¹⁴` by Gronwall with
the Lipschitz constant `5/4`.  The work quadrature is the third component `W`.  Work: an explicit
piecewise-polynomial (Taylor-model) trajectory with rational coefficients on a few hundred
subintervals, with rigorous enclosures of `sin` and `cos` on each; mathlib holds no validated
numerics, so the enclosure arithmetic has to be built; several thousand lines or an external
certificate checked in Lean.  This is the long proof of the track. -/
def pulse_approx : Prop :=
  ∃ g g' : ℝ → ℝ × ℝ × ℝ, g 0 = 0 ∧ ContinuousOn g (Icc 0 π) ∧
    (∀ t ∈ Ico 0 π, HasDerivWithinAt g (g' t) (Ici t) t) ∧
    (∀ t ∈ Ico 0 π, dist (g' t)
      (Patterns.Analysis.IVP.pulseField Patterns.Analysis.IVP.pulseB t (g t)) ≤ 1 / 10 ^ 15) ∧
    |(g π).1 - (-286967010141) / 10 ^ 12| ≤ 45 / 10 ^ 14 ∧
    |(g π).2.1 - 1316359474 / 10 ^ 12| ≤ 45 / 10 ^ 14 ∧
    |(g π).2.2 - 41175898856 / 10 ^ 12| ≤ 45 / 10 ^ 14

end Pilot.Leaf.MA
