import DeltaSpin.Harmonics

/-!
# A meridian turn on the degree-five winding-one harmonics

Added in the edit round (review R3). The spin Form admits every odd degree
at winding k = 1; degree five has bidegree (2,3) and dimension six. The six
polynomials below are harmonic, one for each axial character h̄⁵, h̄³, h̄, h,
h³, h⁵, in that order. The same substitution as in `DeltaSpin.Harmonics`
gives the middle block. No textbook rotation matrix enters.
-/

namespace DeltaSpin

open Real

noncomputable section

def top5 (z w : ℂ) : ℂ := w ^ 2 * (starRingEnd ℂ z) ^ 3
def upper5 (z w : ℂ) : ℂ :=
  3 * w ^ 2 * (starRingEnd ℂ z) ^ 2 * starRingEnd ℂ w - 2 * z * w * (starRingEnd ℂ z) ^ 3
def plus5 (z w : ℂ) : ℂ :=
  z ^ 2 * (starRingEnd ℂ z) ^ 3 - 6 * z * w * (starRingEnd ℂ z) ^ 2 * starRingEnd ℂ w +
    3 * w ^ 2 * starRingEnd ℂ z * (starRingEnd ℂ w) ^ 2
def minus5 (z w : ℂ) : ℂ :=
  w ^ 2 * (starRingEnd ℂ w) ^ 3 - 6 * z * w * starRingEnd ℂ z * (starRingEnd ℂ w) ^ 2 +
    3 * z ^ 2 * (starRingEnd ℂ z) ^ 2 * starRingEnd ℂ w
def lower5 (z w : ℂ) : ℂ :=
  2 * z * w * (starRingEnd ℂ w) ^ 3 - 3 * z ^ 2 * starRingEnd ℂ z * (starRingEnd ℂ w) ^ 2
def bottom5 (z w : ℂ) : ℂ := z ^ 2 * (starRingEnd ℂ w) ^ 3

def diagonal5 (u v : ℝ) : ℝ := u * (u ^ 4 - 6 * u ^ 2 * v ^ 2 + 3 * v ^ 4)
def offDiagonal5 (u v : ℝ) : ℝ := v * (3 * u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4)

/-- With t = |z|², the middle modes are z̄(10t²−12t+3) and w̄(10t²−8t+1);
their Haar squared norms reduce to these radial integrals, both 1/6. -/
theorem quintic_radial_norms :
    (∫ t in (0 : ℝ)..1, t * (10 * t ^ 2 - 12 * t + 3) ^ 2) = 1 / 6 ∧
    (∫ t in (0 : ℝ)..1, (1 - t) * (10 * t ^ 2 - 8 * t + 1) ^ 2) = 1 / 6 := by
  constructor
  · let F := fun t : ℝ => (50/3)*t^6 - 48*t^5 + 51*t^4 - 24*t^3 + (9/2)*t^2
    calc
      _ = F 1 - F 0 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
        · intro t _
          convert (((((hasDerivAt_pow 6 t).const_mul (50/3)).sub
            ((hasDerivAt_pow 5 t).const_mul 48)).add ((hasDerivAt_pow 4 t).const_mul 51)).sub
            ((hasDerivAt_pow 3 t).const_mul 24)).add ((hasDerivAt_pow 2 t).const_mul (9/2))
            using 1
          ring
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      _ = _ := by norm_num [F]
  · let G := fun t : ℝ =>
      52*t^5 - (50/3)*t^6 - 61*t^4 + (100/3)*t^3 - (17/2)*t^2 + 1*t^1
    calc
      _ = G 1 - G 0 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G)
        · intro t _
          convert (((((((hasDerivAt_pow 5 t).const_mul 52).sub
            ((hasDerivAt_pow 6 t).const_mul (50/3))).sub ((hasDerivAt_pow 4 t).const_mul 61)).add
            ((hasDerivAt_pow 3 t).const_mul (100/3))).sub
            ((hasDerivAt_pow 2 t).const_mul (17/2))).add ((hasDerivAt_pow 1 t).const_mul 1))
            using 1
          ring
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      _ = _ := by norm_num [G]

/-- Both middle modes change sign under a full turn. -/
theorem quintic_full_turn (z w : ℂ) :
    plus5 (-z) (-w) = -plus5 z w ∧ minus5 (-z) (-w) = -minus5 z w := by
  simp [plus5, minus5]
  constructor <;> ring

/-- Two ordinary and three conjugate factors: the right character of winding one. -/
theorem quintic_winding_one (h z w : ℂ) (hh : h * starRingEnd ℂ h = 1) :
    plus5 (h*z) (h*w) = starRingEnd ℂ h * plus5 z w ∧
    minus5 (h*z) (h*w) = starRingEnd ℂ h * minus5 z w := by
  simp only [plus5, minus5, map_mul]
  constructor
  · linear_combination (starRingEnd ℂ h * (h * starRingEnd ℂ h + 1) *
      (z ^ 2 * (starRingEnd ℂ z) ^ 3 - 6 * z * w * (starRingEnd ℂ z) ^ 2 * starRingEnd ℂ w +
        3 * w ^ 2 * starRingEnd ℂ z * (starRingEnd ℂ w) ^ 2)) * hh
  · linear_combination (starRingEnd ℂ h * (h * starRingEnd ℂ h + 1) *
      (w ^ 2 * (starRingEnd ℂ w) ^ 3 - 6 * z * w * starRingEnd ℂ z * (starRingEnd ℂ w) ^ 2 +
        3 * z ^ 2 * (starRingEnd ℂ z) ^ 2 * starRingEnd ℂ w)) * hh

/-- The middle pair carries the two axial characters of the doublet. -/
theorem quintic_axial_characters (h z w : ℂ) (hh : h * starRingEnd ℂ h = 1) :
    plus5 (h*z) (starRingEnd ℂ h*w) = starRingEnd ℂ h * plus5 z w ∧
    minus5 (h*z) (starRingEnd ℂ h*w) = h * minus5 z w := by
  simp only [plus5, minus5, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  constructor
  · linear_combination (starRingEnd ℂ h * (h * starRingEnd ℂ h + 1) *
      (z ^ 2 * (starRingEnd ℂ z) ^ 3 - 6 * z * w * (starRingEnd ℂ z) ^ 2 * starRingEnd ℂ w +
        3 * w ^ 2 * starRingEnd ℂ z * (starRingEnd ℂ w) ^ 2)) * hh
  · linear_combination (h * (h * starRingEnd ℂ h + 1) *
      (w ^ 2 * (starRingEnd ℂ w) ^ 3 - 6 * z * w * starRingEnd ℂ z * (starRingEnd ℂ w) ^ 2 +
        3 * z ^ 2 * (starRingEnd ℂ z) ^ 2 * starRingEnd ℂ w)) * hh

/-- Expansion of the two middle quintic modes under the meridian substitution,
in the raw basis of the six harmonics. -/
theorem quintic_turn (u v : ℝ) (z w : ℂ) :
    plus5 (u*z + v*w) (-↑v*z + u*w) =
      10 * (u : ℂ)^3 * v^2 * top5 z w + (-4 * (u : ℂ)^4 * v + 6 * u^2 * v^3) * upper5 z w +
      diagonal5 u v * plus5 z w + offDiagonal5 u v * minus5 z w +
      (-6 * (u : ℂ)^3 * v^2 + 4 * u * v^4) * lower5 z w + 10 * (u : ℂ)^2 * v^3 * bottom5 z w ∧
    minus5 (u*z + v*w) (-↑v*z + u*w) =
      -10 * (u : ℂ)^2 * v^3 * top5 z w + (6 * (u : ℂ)^3 * v^2 - 4 * u * v^4) * upper5 z w -
      offDiagonal5 u v * plus5 z w + diagonal5 u v * minus5 z w +
      (-4 * (u : ℂ)^4 * v + 6 * u^2 * v^3) * lower5 z w + 10 * (u : ℂ)^3 * v^2 * bottom5 z w := by
  simp [top5, upper5, plus5, minus5, lower5, bottom5, diagonal5, offDiagonal5]
  constructor <;> ring

/-- The middle share and the complete share. The outer raw norms are 1/12
(characters h̄³, h³) and 1/60 (h̄⁵, h⁵) against 1/6 for the middle pair,
which gives the weights 1/2 and 1/10 in the second identity. -/
theorem quintic_weights (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    diagonal5 u v ^ 2 + offDiagonal5 u v ^ 2 =
      (1 - 2*(u^2-v^2)^2 + 5*(u^2-v^2)^4)/4 ∧
    diagonal5 u v ^ 2 + offDiagonal5 u v ^ 2 + 10*u^6*v^4 + (-4*u^4*v + 6*u^2*v^3)^2/2 +
      (-6*u^3*v^2 + 4*u*v^4)^2/2 + 10*u^4*v^6 = 1 := by
  have hm : 4*(diagonal5 u v ^ 2 + offDiagonal5 u v ^ 2) =
      (u^2+v^2)*((u^2+v^2)^4 - 2*(u^2+v^2)^2*(u^2-v^2)^2 + 5*(u^2-v^2)^4) := by
    unfold diagonal5 offDiagonal5
    ring
  have ha : diagonal5 u v ^ 2 + offDiagonal5 u v ^ 2 + 10*u^6*v^4 +
      (-4*u^4*v + 6*u^2*v^3)^2/2 + (-6*u^3*v^2 + 4*u*v^4)^2/2 + 10*u^4*v^6 =
      (u^2+v^2)^5 := by
    unfold diagonal5 offDiagonal5
    ring
  rw [h] at hm ha
  constructor
  · linarith
  · linarith

/-- Squared action in the degree-five middle pair after a meridian turn, for any
complex incident middle pair. As for degree three, reading the turn angle as a
pion angle needs the physical map (CENTRE-ANGLE). -/
theorem projected_quintic (θ : ℝ) (s t : ℂ) :
    let p := diagonal5 (cos (θ/2)) (sin (θ/2))
    let q := offDiagonal5 (cos (θ/2)) (sin (θ/2))
    Complex.normSq (p*s - q*t) + Complex.normSq (q*s + p*t) =
      ((1 - 2*cos θ ^ 2 + 5*cos θ ^ 4)/4) * (Complex.normSq s + Complex.normSq t) := by
  dsimp only
  have h := Real.cos_sq_add_sin_sq (θ/2)
  have hd : cos (θ/2)^2 - sin (θ/2)^2 = cos θ := by
    rw [← Real.cos_two_mul', show 2*(θ/2) = θ by ring]
  rw [block_norm, (quintic_weights _ _ h).1, hd]

end

end DeltaSpin
