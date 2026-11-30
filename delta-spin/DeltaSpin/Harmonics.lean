import Patterns.Analysis.Spin

/-!
# A meridian turn on the winding-one harmonics

The real matrix with first row (u,v) substitutes the first column of g⁻¹U
in M1. The cubic modes below have bidegree (1,2). The two middle modes
have the same Haar norm, as do the two linear coordinates. No external
direction-reading operation occurs in these polynomial identities.
-/

namespace DeltaSpin

open Real

noncomputable section

def top (z w : ℂ) : ℂ := w * (starRingEnd ℂ z) ^ 2
def plus (z w : ℂ) : ℂ :=
  2 * w * starRingEnd ℂ z * starRingEnd ℂ w - z * (starRingEnd ℂ z) ^ 2
def minus (z w : ℂ) : ℂ :=
  w * (starRingEnd ℂ w) ^ 2 - 2 * z * starRingEnd ℂ z * starRingEnd ℂ w
def bottom (z w : ℂ) : ℂ := -z * (starRingEnd ℂ w) ^ 2

def diagonal (u v : ℝ) : ℝ := u * (u ^ 2 - 2 * v ^ 2)
def offDiagonal (u v : ℝ) : ℝ := v * (2 * u ^ 2 - v ^ 2)

/-- Haar normalization of the two source highest harmonics at k = 1. -/
theorem highest_norms :
    (Patterns.Analysis.Spin.hopfIntegral fun η α β =>
      Complex.normSq (Patterns.Analysis.Spin.highestMonomial 0 1 η α β)) = 1 ∧
    (Patterns.Analysis.Spin.hopfIntegral fun η α β =>
      Complex.normSq (Patterns.Analysis.Spin.highestMonomial 1 2 η α β)) = 1 :=
  ⟨Patterns.Analysis.Spin.spin_highest_norm 0 1, Patterns.Analysis.Spin.spin_highest_norm 1 2⟩

/-- The two raw middle modes each have Haar squared norm 1/4. The radial
Haar coordinate is t = |z|² and the azimuthal factors have modulus one. -/
theorem middle_radial_norms :
    (∫ t in (0 : ℝ)..1, t*(2-3*t)^2) = 1/4 ∧
    (∫ t in (0 : ℝ)..1, (1-t)*(1-3*t)^2) = 1/4 := by
  constructor
  · let F := fun t : ℝ => 2*t^2-4*t^3+(9/4)*t^4
    calc
      _ = F 1 - F 0 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
        · intro t _
          convert (((hasDerivAt_pow 2 t).const_mul 2).sub
            ((hasDerivAt_pow 3 t).const_mul 4)).add ((hasDerivAt_pow 4 t).const_mul (9/4))
            using 1 <;> ring
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      _ = _ := by norm_num [F]
  · let F := fun t : ℝ => t-(7/2)*t^2+5*t^3-(9/4)*t^4
    calc
      _ = F 1 - F 0 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
        · intro t _
          convert ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).const_mul (7/2))).add
            ((hasDerivAt_pow 3 t).const_mul 5)).sub ((hasDerivAt_pow 4 t).const_mul (9/4)))
            using 1
          · funext y
            change y - (7/2)*y^2 + 5*y^3 - (9/4)*y^4 = _
            simp only [Pi.sub_apply, Pi.add_apply, id_eq]
          · ring
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      _ = _ := by norm_num [F]

/-- Both central modes in each sector have the same sign under a full turn. -/
theorem full_turn (z w : ℂ) :
    starRingEnd ℂ (-z) = -starRingEnd ℂ z ∧ starRingEnd ℂ (-w) = -starRingEnd ℂ w ∧
    plus (-z) (-w) = -plus z w ∧ minus (-z) (-w) = -minus z w := by
  simp [plus, minus]
  constructor <;> ring

/-- The same right character as the linear modes, including for the mixed cubic terms. -/
theorem winding_one (h z w : ℂ) (hh : h * starRingEnd ℂ h = 1) :
    plus (h*z) (h*w) = starRingEnd ℂ h * plus z w ∧
    minus (h*z) (h*w) = starRingEnd ℂ h * minus z w := by
  simp only [plus, minus, map_mul]
  constructor
  · linear_combination (starRingEnd ℂ h * (2*w*starRingEnd ℂ z*starRingEnd ℂ w -
        z*(starRingEnd ℂ z)^2)) * hh
  · linear_combination (starRingEnd ℂ h * (w*(starRingEnd ℂ w)^2 -
        2*z*starRingEnd ℂ z*starRingEnd ℂ w)) * hh

/-- The two middle lines carry the same axial characters as the doublet under
the diagonal meridian-axis lift. Here h is the unit half-angle phase. -/
theorem axial_characters (h z w : ℂ) (hh : h * starRingEnd ℂ h = 1) :
    plus (h*z) (starRingEnd ℂ h*w) = starRingEnd ℂ h * plus z w ∧
    minus (h*z) (starRingEnd ℂ h*w) = h * minus z w := by
  simp only [plus, minus, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  constructor
  · linear_combination (starRingEnd ℂ h * (2*w*starRingEnd ℂ z*starRingEnd ℂ w -
        z*(starRingEnd ℂ z)^2)) * hh
  · linear_combination (h * (w*(starRingEnd ℂ w)^2 -
        2*z*starRingEnd ℂ z*starRingEnd ℂ w)) * hh

/-- M1 on the two normalized central lines of the linear harmonic. The common
normalizing factor of the two lines cancels in the matrix. -/
theorem linear_turn (u v : ℝ) (z w : ℂ) :
    starRingEnd ℂ (u*z + v*w) = u*starRingEnd ℂ z + v*starRingEnd ℂ w ∧
    starRingEnd ℂ (-↑v*z + u*w) = -↑v*starRingEnd ℂ z + u*starRingEnd ℂ w := by
  simp

/-- Expansion of the actual winding-one cubic modes under the same substitution.
The coefficients on the two outer lines are in the displayed raw basis. -/
theorem cubic_turn (u v : ℝ) (z w : ℂ) :
    plus (u*z + v*w) (-↑v*z + u*w) =
      -3 * (u : ℂ)^2 * v * top z w + diagonal u v * plus z w +
      offDiagonal u v * minus z w + 3 * u * (v : ℂ)^2 * bottom z w ∧
    minus (u*z + v*w) (-↑v*z + u*w) =
      3 * u * (v : ℂ)^2 * top z w - offDiagonal u v * plus z w +
      diagonal u v * minus z w + 3 * (u : ℂ)^2 * v * bottom z w := by
  simp [top, plus, minus, bottom, diagonal, offDiagonal]
  constructor <;> ring

/-- Squared norm of the two-component projection, for arbitrary complex phases. -/
theorem block_norm (a b : ℝ) (s t : ℂ) :
    Complex.normSq (a*s - b*t) + Complex.normSq (b*s + a*t) =
      (a^2 + b^2) * (Complex.normSq s + Complex.normSq t) := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Algebra of the middle projection and its complementary two lines. -/
theorem cubic_weights (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    diagonal u v ^ 2 + offDiagonal u v ^ 2 = (1 + 3*(u^2-v^2)^2)/4 ∧
    diagonal u v ^ 2 + offDiagonal u v ^ 2 + 3*u^2*v^2 = 1 := by
  have hm : 4*(diagonal u v ^ 2 + offDiagonal u v ^ 2) =
      (u^2 + v^2)*((u^2+v^2)^2 + 3*(u^2-v^2)^2) := by
    unfold diagonal offDiagonal
    ring
  have ha : diagonal u v ^ 2 + offDiagonal u v ^ 2 + 3*u^2*v^2*(u^2+v^2) =
      (u^2+v^2)^3 := by
    unfold diagonal offDiagonal
    ring
  rw [h] at hm ha
  constructor <;> linarith

/-- Squared action in the middle pair after a meridian turn. The angle in this
identity is a turn angle. Reading it as a pion angle needs a physical map. -/
theorem projected_turn (θ : ℝ) (s t : ℂ) :
    let u := cos (θ/2)
    let v := sin (θ/2)
    let p := diagonal u v
    let q := offDiagonal u v
    let N := Complex.normSq s + Complex.normSq t
    Complex.normSq (u*s - v*t) + Complex.normSq (v*s + u*t) = N ∧
    Complex.normSq (p*s - q*t) + Complex.normSq (q*s + p*t) =
      ((1 + 3*cos θ ^ 2)/4) * N := by
  dsimp only
  have h := Real.cos_sq_add_sin_sq (θ/2)
  have hd : cos (θ/2)^2 - sin (θ/2)^2 = cos θ := by
    rw [← Real.cos_two_mul', show 2*(θ/2) = θ by ring]
  rw [block_norm, block_norm, h, one_mul, (cubic_weights _ _ h).1, hd]
  exact ⟨rfl, rfl⟩

end

end DeltaSpin
