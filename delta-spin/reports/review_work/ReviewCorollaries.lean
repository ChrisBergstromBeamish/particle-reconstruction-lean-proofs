import DeltaSpin

/-!
# Reviewer's scratch corollaries for DELTA-1 (review only, not part of the library)

R-A. Degree one alone, on any axially diagonal registration: the reading is
     a + b x with no x² term, for arbitrary complex entrance/exit products S_ij
     (any number of coherent degree-one couplings) and arbitrary real weights.
R-B. The reflected channel identification (diag(1,-1) B₁ diag(1,-1) with B₃):
     the interference term is Re(s̄p)(3x²-1), not 2 Re(s̄p) x.
R-C. On the page's scalar coherent form, 16c² + 9b² ≤ 48ac, hence c ≤ 3a.
-/

namespace DeltaSpin.Review

open Complex

/-- R-A. Rates of the four entries of B₁ = [[u,-v],[v,u]] with arbitrary
complex products S_ij of exit and entrance factors and real weights w_ij
(readout weight times incident weight). -/
theorem degree_one_no_square (u v : ℝ) (h : u^2 + v^2 = 1)
    (S00 S01 S10 S11 : ℂ) (w00 w01 w10 w11 : ℝ) :
    w00 * normSq ((u:ℂ) * S00) + w01 * normSq (-(v:ℂ) * S01) +
      w10 * normSq ((v:ℂ) * S10) + w11 * normSq ((u:ℂ) * S11) =
    ((w00 * normSq S00 + w11 * normSq S11) + (w01 * normSq S01 + w10 * normSq S10)) / 2 +
      ((w00 * normSq S00 + w11 * normSq S11) - (w01 * normSq S01 + w10 * normSq S10)) / 2 *
        (u^2 - v^2) := by
  simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal]
  linear_combination
    ((w00 * normSq S00 + w11 * normSq S11) + (w01 * normSq S01 + w10 * normSq S10)) / 2 * h

/-- R-B. The reflected identification of the degree-one channel. -/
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

/-- R-C. The scalar coherent form bounds the ratio: 16c² + 9b² ≤ 48ac, so c ≤ 3a. -/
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

end DeltaSpin.Review

#print axioms DeltaSpin.Review.degree_one_no_square
#print axioms DeltaSpin.Review.reflected_quadratic
#print axioms DeltaSpin.Review.scalar_coherent_ratio
