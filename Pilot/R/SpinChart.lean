import Pilot.R.Leaves
import Patterns.Analysis.Spin

/-!
# Pilot.R.SpinChart: the chart forms, their curvature and the `j = 3/2` orbit (track R, 29 November 2026)

Faithful statements and closures for `S.CHART.forms` (S302-303), `S.CHART.curv` (S303) and `S.CHART.orbit` (S309).
The connection form `a_c = −iu†du` is computed here from the coefficient vectors by differentiation, component by
component (`dθ` and `dφ`), not supplied. The vectors of a component are `c_k(θ) e^{ikφ}` with real `c_k`; the
shared step (`msg_810`) is `conn_phi_term`: such a component contributes `k c_k²` to the `dφ` part.
-/

open Real Complex

namespace Pilot.R.SC

/-- A coefficient vector of `m` components on a chart `(θ, φ)`. -/
abbrev Vec (m : ℕ) := Fin m → ℝ → ℝ → ℂ

/-- The `dθ` component of `a_c = −iu†du`. -/
noncomputable def connθ {m : ℕ} (u : Vec m) (θ φ : ℝ) : ℂ :=
  -Complex.I * ∑ k, starRingEnd ℂ (u k θ φ) * deriv (fun t => u k t φ) θ

/-- The `dφ` component of `a_c = −iu†du`. -/
noncomputable def connφ {m : ℕ} (u : Vec m) (θ φ : ℝ) : ℂ :=
  -Complex.I * ∑ k, starRingEnd ℂ (u k θ φ) * deriv (fun t => u k θ t) φ

/-- A component `c(θ) e^{ijφ}` with real amplitude. -/
noncomputable def term (c : ℝ → ℝ) (j : ℝ) (θ φ : ℝ) : ℂ := (c θ : ℂ) * Complex.exp ((j * φ : ℝ) * Complex.I)

lemma term_dphi (c : ℝ → ℝ) (j θ : ℝ) :
    deriv (fun t => term c j θ t) = fun t => ((j : ℂ) * Complex.I) * term c j θ t := by
  funext t
  have hin : HasDerivAt (fun t : ℝ => (((j * t : ℝ)) : ℂ) * Complex.I) ((j : ℂ) * Complex.I) t := by
    have := (((hasDerivAt_id' t).const_mul j).ofReal_comp).mul_const Complex.I
    convert this using 1; push_cast; ring
  have := hin.cexp.const_mul (c θ : ℂ)
  unfold term
  rw [this.deriv]; ring

lemma term_dtheta (c c' : ℝ → ℝ) (hc : ∀ θ, HasDerivAt c (c' θ) θ) (j φ : ℝ) :
    deriv (fun t => term c j t φ) = fun t => (c' t : ℂ) * Complex.exp ((j * φ : ℝ) * Complex.I) := by
  funext t
  have := ((hc t).ofReal_comp).mul_const (Complex.exp ((j * φ : ℝ) * Complex.I))
  unfold term
  rw [this.deriv]

lemma conj_exp_mul_exp (x : ℝ) : starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I)) *
    Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    show (x : ℂ) * -Complex.I + (x : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]

/-- The shared step: a component `c(θ)e^{ijφ}` contributes `j c²` to the `dφ` part of `−iu†du`. -/
lemma conn_phi_term (c : ℝ → ℝ) (j θ φ : ℝ) :
    -Complex.I * (starRingEnd ℂ (term c j θ φ) * deriv (fun t => term c j θ t) φ) = ((j * c θ ^ 2 : ℝ) : ℂ) := by
  rw [term_dphi]
  unfold term
  have h := conj_exp_mul_exp (j * φ)
  simp only [map_mul, Complex.conj_ofReal]
  push_cast at h ⊢
  linear_combination (-(Complex.I ^ 2) * (j : ℂ) * (c θ : ℂ) ^ 2) * h - (j : ℂ) * (c θ : ℂ) ^ 2 * Complex.I_sq

/-- A component `c(θ)e^{ijφ}` contributes `−i c c′` to the `dθ` part. -/
lemma conn_theta_term (c c' : ℝ → ℝ) (hc : ∀ θ, HasDerivAt c (c' θ) θ) (j θ φ : ℝ) :
    -Complex.I * (starRingEnd ℂ (term c j θ φ) * deriv (fun t => term c j t φ) θ) =
      -Complex.I * ((c θ * c' θ : ℝ) : ℂ) := by
  rw [term_dtheta c c' hc]
  unfold term
  have h := conj_exp_mul_exp (j * φ)
  simp only [map_mul, Complex.conj_ofReal]
  push_cast at h ⊢
  linear_combination (-Complex.I * (c θ : ℂ) * (c' θ : ℂ)) * h

/-! ### The projective line `u_N = (cos(θ/2), e^{iφ}sin(θ/2))`, `u_S = e^{−iφ}u_N` -/

noncomputable def cH (θ : ℝ) : ℝ := Real.cos (θ / 2)
noncomputable def sH (θ : ℝ) : ℝ := Real.sin (θ / 2)

lemma cH_d (θ : ℝ) : HasDerivAt cH (-(1 / 2) * Real.sin (θ / 2)) θ := by
  have := ((hasDerivAt_id' θ).div_const 2).cos
  unfold cH; convert this using 1; ring
lemma sH_d (θ : ℝ) : HasDerivAt sH ((1 / 2) * Real.cos (θ / 2)) θ := by
  have := ((hasDerivAt_id' θ).div_const 2).sin
  unfold sH; convert this using 1; ring

/-- `u_N`. -/
noncomputable def uN : Vec 2 := ![term cH 0, term sH 1]
/-- `u_S = e^{−iφ}u_N`: components `e^{−iφ}cos(θ/2)` and `sin(θ/2)`. -/
noncomputable def uS : Vec 2 := ![term cH (-1), term sH 0]

lemma uS_eq (θ φ : ℝ) (k : Fin 2) :
    uS k θ φ = Complex.exp (((-1 : ℝ) * φ : ℝ) * Complex.I) * uN k θ φ := by
  fin_cases k
  · show term cH (-1) θ φ = Complex.exp (((-1 : ℝ) * φ : ℝ) * Complex.I) * term cH 0 θ φ
    unfold term
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    ring
  · show term sH 0 θ φ = Complex.exp (((-1 : ℝ) * φ : ℝ) * Complex.I) * term sH 1 θ φ
    unfold term
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one, one_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    rw [show -1 * (φ : ℂ) * Complex.I + (φ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, mul_one]

end Pilot.R.SC

open Pilot.R.SC

/-- **Faithful statement of `S.CHART.forms`** (S302-303). Source: "On a projective line in coefficient space, take
`u_N = (cos(θ/2), e^{iφ}sin(θ/2))`, `u_S = e^{−iφ}u_N`. The two local connection forms differ by `dφ`." With
`a_c = −iu†du` computed by differentiating each chart's vector: `a_N = sin²(θ/2) dφ`, `a_S = −cos²(θ/2) dφ`
(both `dθ` parts zero), and `a_N − a_S = dφ`, at every point of the charts. Audit (LEAN-3, M): "Proves a_N's
dphi-component sin^2(theta/2) and the identity sin^2 - 1 = -cos^2; a_S is not computed from u_S = e^{-i phi} u_N,
so the difference dphi is not derived (findings A2)." -/
def Pilot.Faithful.S_CHART_forms : Prop :=
  (∀ θ φ (k : Fin 2), uS k θ φ = Complex.exp (((-1 : ℝ) * φ : ℝ) * Complex.I) * uN k θ φ) ∧
  ∀ θ φ : ℝ,
    connθ uN θ φ = 0 ∧ connφ uN θ φ = ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) ∧
    connθ uS θ φ = 0 ∧ connφ uS θ φ = ((-(Real.cos (θ / 2) ^ 2) : ℝ) : ℂ) ∧
    connφ uN θ φ - connφ uS θ φ = 1 ∧ connθ uN θ φ - connθ uS θ φ = 0

namespace Pilot.R.SC

lemma line_conn (θ φ : ℝ) :
    connθ uN θ φ = 0 ∧ connφ uN θ φ = ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) ∧
    connθ uS θ φ = 0 ∧ connφ uS θ φ = ((-(Real.cos (θ / 2) ^ 2) : ℝ) : ℂ) := by
  have hθ : ∀ (j₁ j₂ : ℝ), -Complex.I * (starRingEnd ℂ (term cH j₁ θ φ) * deriv (fun t => term cH j₁ t φ) θ +
      starRingEnd ℂ (term sH j₂ θ φ) * deriv (fun t => term sH j₂ t φ) θ) = 0 := by
    intro j₁ j₂
    rw [mul_add, conn_theta_term cH _ cH_d, conn_theta_term sH _ sH_d]
    unfold cH sH
    push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold connθ uN; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]; exact hθ 0 1
  · unfold connφ uN; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [mul_add, conn_phi_term, conn_phi_term]; unfold sH; push_cast; ring
  · unfold connθ uS; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]; exact hθ (-1) 0
  · unfold connφ uS; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [mul_add, conn_phi_term, conn_phi_term]; unfold cH; push_cast; ring

end Pilot.R.SC

theorem Pilot.Closed.S_CHART_forms : Pilot.Faithful.S_CHART_forms := by
  refine ⟨uS_eq, fun θ φ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := line_conn θ φ
  refine ⟨h1, h2, h3, h4, ?_, by rw [h1, h3, sub_self]⟩
  rw [h2, h4, ← Complex.ofReal_sub, ← Complex.ofReal_one]
  congr 1
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- **Faithful statement of `S.CHART.curv`** (S303). Source: "The fixed-action curvature is `Q da_c` and its integral
is `2πQ`. This integral exists for every `Q > 0`." With `a_c` the computed connection of either chart, the curvature
density `Q(∂_θa_φ − ∂_φa_θ)` is `(Q/2)sin θ` in both charts (they agree, as forms differing by `dφ` must), and its
integral over the sphere `θ ∈ [0, π]`, `φ ∈ [0, 2π]` is `2πQ`, for every `Q > 0`. Audit (LEAN-3, M): "Integrates a
supplied density (Q/2) sin theta; the step Q da_c = (Q/2) sin theta dtheta^dphi is not in the Spin module (findings
A3)." -/
def Pilot.Faithful.S_CHART_curv : Prop :=
  ∀ Q : ℝ, 0 < Q →
    (∀ θ φ, (Q : ℂ) * (deriv (fun t => connφ uN t φ) θ - deriv (fun t => connθ uN θ t) φ) =
      ((Q / 2 * Real.sin θ : ℝ) : ℂ)) ∧
    (∀ θ φ, (Q : ℂ) * (deriv (fun t => connφ uS t φ) θ - deriv (fun t => connθ uS θ t) φ) =
      ((Q / 2 * Real.sin θ : ℝ) : ℂ)) ∧
    (∫ _ in (0:ℝ)..2 * π, ∫ θ in (0:ℝ)..π, Q / 2 * Real.sin θ) = 2 * π * Q

namespace Pilot.R.SC

lemma sq_half_deriv (θ : ℝ) :
    HasDerivAt (fun t => ((Real.sin (t / 2) ^ 2 : ℝ) : ℂ)) (((1 / 2 * Real.sin θ : ℝ) : ℂ)) θ := by
  have := (((hasDerivAt_id' θ).div_const 2).sin.pow 2).ofReal_comp
  convert this using 1
  rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  push_cast; ring_nf

lemma curv_density {m : ℕ} (u : Vec m) (f : ℝ → ℝ) (c : ℝ)
    (hφ : ∀ t φ, connφ u t φ = ((f t : ℝ) : ℂ)) (hθ : ∀ t φ, connθ u t φ = 0)
    (hf : ∀ θ, HasDerivAt (fun t => ((f t : ℝ) : ℂ)) (((1 / 2 * Real.sin θ : ℝ) : ℂ)) θ) (Q θ φ : ℝ) :
    (Q : ℂ) * (deriv (fun t => connφ u t φ) θ - deriv (fun t => connθ u θ t) φ) =
      ((Q / 2 * Real.sin θ : ℝ) : ℂ) := by
  have e1 : (fun t => connφ u t φ) = fun t => ((f t : ℝ) : ℂ) := funext fun t => hφ t φ
  have e2 : (fun t => connθ u θ t) = fun _ => (0 : ℂ) := funext fun t => hθ θ t
  rw [e1, e2, (hf θ).deriv, deriv_const]
  push_cast; ring

end Pilot.R.SC

theorem Pilot.Closed.S_CHART_curv : Pilot.Faithful.S_CHART_curv := by
  intro Q _
  refine ⟨fun θ φ => curv_density uN (fun t => Real.sin (t / 2) ^ 2) 0 (fun t φ => (line_conn t φ).2.1)
      (fun t φ => (line_conn t φ).1) sq_half_deriv Q θ φ, fun θ φ => ?_,
    Patterns.Analysis.Spin.chart_curvature_integral Q⟩
  refine curv_density uS (fun t => -(Real.cos (t / 2) ^ 2)) 0 (fun t φ => (line_conn t φ).2.2.2)
    (fun t φ => (line_conn t φ).2.2.1) (fun θ => ?_) Q θ φ
  have hev : (fun t => (((-(Real.cos (t / 2) ^ 2)) : ℝ) : ℂ)) = fun t => ((Real.sin (t / 2) ^ 2 : ℝ) : ℂ) - 1 := by
    funext t
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [hev]
  simpa using (sq_half_deriv θ).sub_const 1

/-! ## S.CHART.orbit -/

namespace Pilot.R.SC

/-- The amplitudes of the highest-weight rotation orbit at `j = 3/2`:
`(cos³, √3 cos² sin, √3 cos sin², sin³)` of `θ/2`, on the phases `e^{ikφ}`, `k = 0, 1, 2, 3`. -/
noncomputable def oc : Fin 4 → ℝ → ℝ
  | 0 => fun θ => Real.cos (θ / 2) ^ 3
  | 1 => fun θ => Real.sqrt 3 * Real.cos (θ / 2) ^ 2 * Real.sin (θ / 2)
  | 2 => fun θ => Real.sqrt 3 * Real.cos (θ / 2) * Real.sin (θ / 2) ^ 2
  | 3 => fun θ => Real.sin (θ / 2) ^ 3

/-- The orbit vector. -/
noncomputable def uOrb : Vec 4 := fun k => term (oc k) (k : ℕ)

/-- The line of the full four-mode family spanned by the first two basis vectors. -/
noncomputable def uLine : Vec 4 := ![term cH 0, term sH 1, fun _ _ => 0, fun _ _ => 0]

lemma orbit_connφ (θ φ : ℝ) : connφ uOrb θ φ = ((3 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  unfold connφ
  rw [Finset.mul_sum]
  simp only [uOrb]
  simp_rw [conn_phi_term]
  rw [← Complex.ofReal_sum]
  congr 1
  rw [Fin.sum_univ_four]
  simp only [oc, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hthree : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hthree]
  push_cast
  linear_combination (Patterns.Analysis.Spin.three_halves_orbit θ) +
    (Real.cos (θ / 2) ^ 4 * Real.sin (θ / 2) ^ 2 + 2 * Real.cos (θ / 2) ^ 2 * Real.sin (θ / 2) ^ 4) * h3

lemma oc_diff (k : Fin 4) : Differentiable ℝ (oc k) := by
  fin_cases k <;> simp only [oc] <;> fun_prop

lemma oc_norm (t : ℝ) : ∑ k, oc k t ^ 2 = 1 := by
  rw [Fin.sum_univ_four]
  simp only [oc]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := Real.sin_sq_add_cos_sq (t / 2)
  have : (Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2) ^ 3 = 1 := by rw [h]; norm_num
  linear_combination this + (Real.cos (t / 2) ^ 4 * Real.sin (t / 2) ^ 2 +
    Real.cos (t / 2) ^ 2 * Real.sin (t / 2) ^ 4) * h3

lemma orbit_connθ (θ φ : ℝ) : connθ uOrb θ φ = 0 := by
  unfold connθ
  rw [Finset.mul_sum]
  simp only [uOrb]
  simp_rw [fun k => conn_theta_term (oc k) (deriv (oc k)) (fun t => ((oc_diff k) t).hasDerivAt) (k : ℕ) θ φ]
  rw [← Finset.mul_sum, ← Complex.ofReal_sum]
  have hS : HasDerivAt (fun t => ∑ k, oc k t ^ 2) (∑ k, 2 * oc k θ * deriv (oc k) θ) θ := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (((oc_diff k) θ).hasDerivAt).pow 2)
    convert this using 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    push_cast; ring
  have h1 : (fun t => ∑ k, oc k t ^ 2) = fun _ => (1 : ℝ) := funext oc_norm
  rw [h1] at hS
  have h0 := hS.unique (hasDerivAt_const θ (1 : ℝ))
  have : ∑ k, oc k θ * deriv (oc k) θ = 0 := by
    have : ∑ k, 2 * oc k θ * deriv (oc k) θ = 2 * ∑ k, oc k θ * deriv (oc k) θ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    linarith
  rw [this]; simp

lemma line_connφ (θ φ : ℝ) : connφ uLine θ φ = ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  unfold connφ uLine
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, map_zero, zero_mul, add_zero]
  rw [mul_add, conn_phi_term, conn_phi_term]; unfold sH; push_cast; ring

lemma line_connθ (θ φ : ℝ) : connθ uLine θ φ = 0 := by
  unfold connθ uLine
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, map_zero, zero_mul, add_zero]
  rw [mul_add, conn_theta_term cH _ cH_d, conn_theta_term sH _ sH_d]
  unfold cH sH
  push_cast; ring

lemma period_test (test : ℝ → Prop) (s : ℝ) (hs : 0 < s) (hC : Pilot.Leaf.H_C_LIFT test s) (c Q : ℝ)
    (hc : 0 < c) : test (c * (2 * π * Q)) ↔ ∃ m : ℤ, c * Q / s = m := by
  rw [hC, Patterns.Analysis.Spin.exp_mul_I_eq_one_iff, Real.cos_eq_one_iff]
  have hpi : 0 < 2 * π := by positivity
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by field_simp at hm ⊢; linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by field_simp at hm ⊢; linarith⟩

end Pilot.R.SC

/-- **Faithful statement of `S.CHART.orbit`** (S309). Source: "C-DOMAIN applies the comparison to every projective
line of an admitted finite family. Testing only the highest-weight rotation orbit at `j = 3/2` would give the weaker
condition `3Q/s_* ∈ ℤ`. A line in the full four-mode family has period `2πQ`, restoring (6)." The orbit's vector
`(cos³, √3cos²sin, √3cos sin², sin³)(θ/2)` on the phases `e^{ikφ}` and a line of the four-mode family are given;
their connections are computed (`a_φ = 3sin²(θ/2)` and `sin²(θ/2)`, `a_θ = 0`); their curvature densities are
`(3Q/2)sinθ` and `(Q/2)sinθ`, with periods `3·2πQ` and `2πQ`; under C-LIFT (`H_C_LIFT`, **UNTRACED**: a loop of
period `P` passes exactly when `e^{iP/s_*} = 1`) the orbit passes exactly when `3Q/s_* ∈ ℤ` and the line exactly when
`Q/s_* ∈ ℤ`; and the orbit test is weaker (`Q = s_*/3` passes it and fails the line). Audit (LEAN-3, M): "Proves a
binomial mean identity with typed-in weights; the orbit coefficients and the test e^{2pi i 3Q/s} = 1 iff 3Q/s in Z
are not stated (findings A4)." -/
def Pilot.Faithful.S_CHART_orbit : Prop :=
  (∀ θ φ, connφ uOrb θ φ = ((3 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) ∧ connθ uOrb θ φ = 0) ∧
  (∀ θ φ, connφ uLine θ φ = ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) ∧ connθ uLine θ φ = 0) ∧
  (∀ Q θ φ : ℝ, (Q : ℂ) * (deriv (fun t => connφ uOrb t φ) θ - deriv (fun t => connθ uOrb θ t) φ) =
      ((3 * (Q / 2 * Real.sin θ) : ℝ) : ℂ)) ∧
  (∀ Q θ φ : ℝ, (Q : ℂ) * (deriv (fun t => connφ uLine t φ) θ - deriv (fun t => connθ uLine θ t) φ) =
      ((Q / 2 * Real.sin θ : ℝ) : ℂ)) ∧
  (∀ Q : ℝ, (∫ _ in (0:ℝ)..2 * π, ∫ θ in (0:ℝ)..π, 3 * (Q / 2 * Real.sin θ)) = 3 * (2 * π * Q)) ∧
  (∀ Q : ℝ, (∫ _ in (0:ℝ)..2 * π, ∫ θ in (0:ℝ)..π, Q / 2 * Real.sin θ) = 2 * π * Q) ∧
  ∀ (test : ℝ → Prop) (s : ℝ), 0 < s → Pilot.Leaf.H_C_LIFT test s →
    (∀ Q, test (3 * (2 * π * Q)) ↔ ∃ m : ℤ, 3 * Q / s = m) ∧
    (∀ Q, test (1 * (2 * π * Q)) ↔ ∃ m : ℤ, 1 * Q / s = m) ∧
    test (3 * (2 * π * (s / 3))) ∧ ¬ test (1 * (2 * π * (s / 3)))

theorem Pilot.Closed.S_CHART_orbit : Pilot.Faithful.S_CHART_orbit := by
  have dorb : ∀ θ, HasDerivAt (fun t => ((3 * Real.sin (t / 2) ^ 2 : ℝ) : ℂ)) (((3 * (1 / 2 * Real.sin θ)) : ℝ) : ℂ) θ := by
    intro θ
    have := (sq_half_deriv θ).const_mul (3 : ℂ)
    convert this using 1
    · funext t; push_cast; ring
    · push_cast; ring
  refine ⟨fun θ φ => ⟨orbit_connφ θ φ, orbit_connθ θ φ⟩, fun θ φ => ⟨line_connφ θ φ, line_connθ θ φ⟩,
    fun Q θ φ => ?_, fun Q θ φ => curv_density uLine (fun t => Real.sin (t / 2) ^ 2) 0
      (fun t φ => line_connφ t φ) (fun t φ => line_connθ t φ) sq_half_deriv Q θ φ, fun Q => ?_,
    Patterns.Analysis.Spin.chart_curvature_integral, fun test s hs hC => ?_⟩
  · have e1 : (fun t => connφ uOrb t φ) = fun t => ((3 * Real.sin (t / 2) ^ 2 : ℝ) : ℂ) :=
      funext fun t => orbit_connφ t φ
    have e2 : (fun t => connθ uOrb θ t) = fun _ => (0 : ℂ) := funext fun t => orbit_connθ θ t
    rw [e1, e2, (dorb θ).deriv, deriv_const]
    push_cast; ring
  · simp only [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have t3 := period_test test s hs hC 3
    have t1 := period_test test s hs hC 1
    refine ⟨fun Q => t3 Q (by norm_num), fun Q => t1 Q one_pos, ?_, ?_⟩
    · rw [t3 (s / 3) (by norm_num)]; exact ⟨1, by field_simp; norm_num⟩
    · rw [t1 (s / 3) one_pos]
      rintro ⟨m, hm⟩
      have : (1:ℝ) / 3 = m := by rw [← hm]; field_simp
      have h3 : (3:ℝ) * m = 1 := by rw [← this]; norm_num
      have : (3 * m : ℤ) = 1 := by exact_mod_cast h3
      omega
