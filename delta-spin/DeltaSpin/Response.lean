import DeltaSpin.Harmonics

/-!
# Two coherent central projections

This is an algebraic comparison for two specified amplitudes on the same
incoming and outgoing channels. The common entrance, centre readout and
coherence are hypotheses of its physical interpretation.
-/

namespace DeltaSpin

noncomputable section

/-- Squared norm of an observed column. Each column has the same squared
norm, so the incoherent equal-column mean gives exactly this expression. -/
def twoWaveReading (u v : ℝ) (s p : ℂ) : ℝ :=
  Complex.normSq (u*s + diagonal u v*p) +
  Complex.normSq (v*s + offDiagonal u v*p)

theorem mixed_quadratic (u v : ℝ) (h : u^2 + v^2 = 1) (s p : ℂ) :
    let x := u^2-v^2
    twoWaveReading u v s p = Complex.normSq s +
      2 * ((starRingEnd ℂ s)*p).re * x + Complex.normSq p * ((1+3*x^2)/4) := by
  dsimp only
  have hx : u*diagonal u v + v*offDiagonal u v = u^2-v^2 := by
    calc
      _ = (u^2-v^2)*(u^2+v^2) := by unfold diagonal offDiagonal; ring
      _ = _ := by rw [h, mul_one]
  calc
    _ = (u^2+v^2)*Complex.normSq s +
        2*((starRingEnd ℂ s)*p).re*(u*diagonal u v + v*offDiagonal u v) +
        Complex.normSq p*(diagonal u v ^ 2 + offDiagonal u v ^ 2) := by
          simp [twoWaveReading, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
          ring
    _ = _ := by rw [h, one_mul, hx, (cubic_weights _ _ h).1]

/-- The inverse and its interference constraint for a + b x + c x².
Amplitude squares have units of differential cross section after the common
conversion has been absorbed into both amplitudes. -/
theorem coefficient_constraints (s p : ℂ) :
    let a := Complex.normSq s + Complex.normSq p / 4
    let b := 2*((starRingEnd ℂ s)*p).re
    let c := 3*Complex.normSq p/4
    4*c/3 = Complex.normSq p ∧ a-c/3 = Complex.normSq s ∧
      b^2 ≤ 4*(a-c/3)*(4*c/3) := by
  dsimp only
  have hp : 4*(3*Complex.normSq p/4)/3 = Complex.normSq p := by ring
  have hs : Complex.normSq s + Complex.normSq p/4 - 3*Complex.normSq p/4/3 =
      Complex.normSq s := by ring
  refine ⟨hp, hs, ?_⟩
  rw [hp, hs]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  nlinarith [sq_nonneg (s.re*p.im - s.im*p.re)]

/-- A linear functional of the three coefficients is a square for every
real r. One such functional tests the published peak intervals directly. -/
theorem coherent_square (s p : ℂ) (r : ℝ) :
    let a := Complex.normSq s + Complex.normSq p / 4
    let b := 2 * ((starRingEnd ℂ s) * p).re
    let c := 3 * Complex.normSq p / 4
    a - r * b + (4 * r ^ 2 - 1) * c / 3 = Complex.normSq (s - r * p) := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- If a common scale K covers two extreme y/f values within relative
error ε, their separation forces this lower bound on ε. -/
theorem remainder_bound (H L K ε : ℝ) (h : 0 < H+L)
    (hH : (1-ε)*H ≤ K) (hL : K ≤ (1+ε)*L) : (H-L)/(H+L) ≤ ε := by
  apply (div_le_iff₀ h).2
  linarith

/-! ## Added in the edit round (review R2 and R3; the reviewer's corollaries) -/

/-- Degree one alone, on any registration diagonal in the axial characters.
The four entries of B₁ = [[u,-v],[v,u]] carry arbitrary complex products S_ij
of exit and entrance factors (any number of coherent degree-one couplings) and
real weights w_ij (readout weight times incident weight). The rate is a
combination of (1+x)/2 and (1-x)/2 with x = u² - v²: it has no x² term. -/
theorem degree_one_no_square (u v : ℝ) (h : u^2 + v^2 = 1)
    (S00 S01 S10 S11 : ℂ) (w00 w01 w10 w11 : ℝ) :
    w00 * Complex.normSq ((u:ℂ) * S00) + w01 * Complex.normSq (-(v:ℂ) * S01) +
      w10 * Complex.normSq ((v:ℂ) * S10) + w11 * Complex.normSq ((u:ℂ) * S11) =
    ((w00 * Complex.normSq S00 + w11 * Complex.normSq S11) +
        (w01 * Complex.normSq S01 + w10 * Complex.normSq S10)) / 2 +
      ((w00 * Complex.normSq S00 + w11 * Complex.normSq S11) -
        (w01 * Complex.normSq S01 + w10 * Complex.normSq S10)) / 2 * (u^2 - v^2) := by
  simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal]
  linear_combination
    ((w00 * Complex.normSq S00 + w11 * Complex.normSq S11) +
      (w01 * Complex.normSq S01 + w10 * Complex.normSq S10)) / 2 * h

/-- The reflected channel identification for the degree-one amplitude,
s·diag(1,-1)B₁diag(1,-1) + pB₃: the interference term is Re(s̄p)(3x²-1),
since ud - ve = (3x²-1)/2. -/
theorem reflected_quadratic (u v : ℝ) (h : u^2 + v^2 = 1) (s p : ℂ) :
    Complex.normSq (u*s + diagonal u v*p) + Complex.normSq (-(v*s) + offDiagonal u v*p) =
      Complex.normSq s + ((starRingEnd ℂ s)*p).re * (3*(u^2-v^2)^2 - 1) +
        Complex.normSq p * ((1 + 3*(u^2-v^2)^2)/4) := by
  have hx : u*diagonal u v - v*offDiagonal u v = (3*(u^2-v^2)^2 - 1)/2 := by
    have e1 : u*diagonal u v - v*offDiagonal u v = (u^2+v^2)^2 - 6*u^2*v^2 := by
      unfold diagonal offDiagonal; ring
    have e2 : (3*(u^2-v^2)^2 - 1)/2 = (3*((u^2+v^2)^2 - 4*u^2*v^2) - 1)/2 := by ring
    rw [e1, e2, h]; ring
  calc
    _ = (u^2+v^2)*Complex.normSq s +
        2*((starRingEnd ℂ s)*p).re*(u*diagonal u v - v*offDiagonal u v) +
        Complex.normSq p*(diagonal u v ^ 2 + offDiagonal u v ^ 2) := by
          simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
          ring
    _ = _ := by rw [h, one_mul, hx, (cubic_weights _ _ h).1]; ring

/-- On the scalar coherent form of `coefficient_constraints`:
16c² + 9b² ≤ 48ac, hence c ≤ 3a, i.e. c/a ≤ 3/(1 + 9b²/16c²) for c > 0. -/
theorem scalar_coherent_ratio (s p : ℂ) :
    let a := Complex.normSq s + Complex.normSq p / 4
    let b := 2*((starRingEnd ℂ s)*p).re
    let c := 3*Complex.normSq p/4
    16*c^2 + 9*b^2 ≤ 48*a*c ∧ c ≤ 3*a := by
  have h := coefficient_constraints s p
  dsimp only at h ⊢
  obtain ⟨_, _, h3⟩ := h
  have hs := Complex.normSq_nonneg s
  have hp := Complex.normSq_nonneg p
  constructor
  · nlinarith [h3]
  · nlinarith

end

end DeltaSpin
