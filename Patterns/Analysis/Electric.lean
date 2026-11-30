import Mathlib

/-!
# Patterns.Analysis.Electric (agent B, LEAN-2B)

Modal results for the fixed-end electric interval (Q).

Contract claims (LEAN-1, B5): `Q.SPECT` oscillator invariance and modal bound (Q262-273),
`Q.SPECT` equality case at nonzero total (Q308), `Q.TURN` simultaneous-rotation integral and
signed return (Q284-296), D2 signatures `electric_energy_bound`, `electric_equality_case`,
`signed_turn_integral`, `signed_return_iff`.

Carrier.  Modal data at one internal-clock reading: for each mode number `n ≥ 1` a displacement
`X n` and a velocity `V n` in the oriented value plane `ℝ × ℝ`, with summable modal energy
`E_n = (μ/2)(|V_n|² + ω_n²|X_n|²)`, `ω_n = nπv/L`, `μ = αL/2`.  The circulation of mode `n` is
`J_n = ε(X_n, P_n)` with `P_n = μ V_n` and `ε(x, y) = x₁y₂ − x₂y₁` (Q262-265).  That these modal
sums equal the function-space integrals of Q243-249 is the readiness-C bridge `W.TRACE.QCFIGE`;
here the statements are made, and proved, on the modal data.

Physical premises: `Q0` (the electric Form, L2 UNTRACED) selects the carrier; `Qturn` (CU-P11,
L2 UNTRACED) is the application of the whole-turn comparison to a complete wave; electric P5
(`q = κ J_Q`, L2 UNTRACED) identifies the charge.  `Qturn` and P5 appear only as the named
hypotheses of `whole_turn_charge`; every other theorem is mathematics on the carrier.
-/

namespace Patterns.Analysis.Electric

open Real Set Filter Topology

/-! ## The value plane -/

/-- `ε(x, y) = x₁y₂ − x₂y₁`. -/
def eps (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

/-- `|x|²`. -/
def nsq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

/-- `D x = (−x₂, x₁)`, so that `(D x)·y = ε(x, y)` (Q239). -/
def D (x : ℝ × ℝ) : ℝ × ℝ := (-x.2, x.1)

/-- The rotation `R_ψ = exp(ψ D)` of the value plane. -/
noncomputable def R (ψ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (cos ψ * x.1 - sin ψ * x.2, sin ψ * x.1 + cos ψ * x.2)

/-- The Euclidean dot product. -/
def dot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

lemma dot_D (x y : ℝ × ℝ) : dot (D x) y = eps x y := by
  simp only [dot, D, eps]; ring

/-- `ε` is invariant under a simultaneous rotation of both arguments. -/
lemma eps_R (ψ : ℝ) (x y : ℝ × ℝ) : eps (R ψ x) (R ψ y) = eps x y := by
  simp only [eps, R]
  have := sin_sq_add_cos_sq ψ
  linear_combination (x.1 * y.2 - x.2 * y.1) * this

/-! ## One mode: oscillator invariants and the modal bound (Q262-271) -/

/-- `E = (μ/2)(|V|² + ω²|X|²)`. -/
noncomputable def modeEnergy (μ ω : ℝ) (X V : ℝ × ℝ) : ℝ := μ / 2 * (nsq V + ω ^ 2 * nsq X)

/-- `J = ε(X, μV)`. -/
noncomputable def modeJ (μ : ℝ) (X V : ℝ × ℝ) : ℝ := μ * eps X V

/-- Q267: "The oscillator equation `Ẍ_n = −ω_n² X_n` gives `J̇_n = Ė_n = 0`." -/
theorem oscillator_invariants (μ ω : ℝ) {X₁ X₂ V₁ V₂ : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt X₁ (V₁ t) t) (h2 : ∀ t, HasDerivAt X₂ (V₂ t) t)
    (h3 : ∀ t, HasDerivAt V₁ (-ω ^ 2 * X₁ t) t) (h4 : ∀ t, HasDerivAt V₂ (-ω ^ 2 * X₂ t) t)
    (t : ℝ) :
    HasDerivAt (fun t => modeJ μ (X₁ t, X₂ t) (V₁ t, V₂ t)) 0 t ∧
      HasDerivAt (fun t => modeEnergy μ ω (X₁ t, X₂ t) (V₁ t, V₂ t)) 0 t := by
  constructor
  · have := (((h1 t).mul (h4 t)).sub ((h2 t).mul (h3 t))).const_mul μ
    simp only [modeJ, eps]
    convert this using 1; ring
  · have := (((((h3 t).pow 2).add ((h4 t).pow 2))).add
      ((((h1 t).pow 2).add ((h2 t).pow 2)).const_mul (ω ^ 2))).const_mul (μ / 2)
    simp only [modeEnergy, nsq]
    convert this using 1
    push_cast; ring

/-- `a² + b² + w (c² + d²) = 0` with `w > 0` forces `a = b = c = d = 0`. -/
lemma four_sq_zero {a b c d w : ℝ} (hw : 0 < w) (h : a ^ 2 + b ^ 2 + w * (c ^ 2 + d ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hc : 0 ≤ w * (c ^ 2 + d ^ 2) := by positivity
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hcd : c ^ 2 + d ^ 2 = 0 := by
    have : w * (c ^ 2 + d ^ 2) = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact h'
  have hc2 : c ^ 2 = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
  have hd2 : d ^ 2 = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 ha, pow_eq_zero_iff two_ne_zero |>.1 hb,
    pow_eq_zero_iff two_ne_zero |>.1 hc2, pow_eq_zero_iff two_ne_zero |>.1 hd2⟩

/-- Q268-270: `ω |J| ≤ E` on one mode, from `|ε(X, Ẋ)| ≤ |X||Ẋ|` and `2ab ≤ a² + b²`. -/
theorem mode_bound {μ : ℝ} (hμ : 0 ≤ μ) (ω : ℝ) (X V : ℝ × ℝ) :
    ω * |modeJ μ X V| ≤ modeEnergy μ ω X V := by
  simp only [modeJ, modeEnergy, nsq, eps]
  rw [abs_mul, abs_of_nonneg hμ]
  rcases le_total 0 (X.1 * V.2 - X.2 * V.1) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg hμ (add_nonneg (sq_nonneg (V.1 + ω * X.2)) (sq_nonneg (V.2 - ω * X.1)))]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg hμ (add_nonneg (sq_nonneg (V.1 - ω * X.2)) (sq_nonneg (V.2 + ω * X.1)))]

/-- Equality in the one-mode bound at nonzero circulation is circular polarisation of the sense of
`J`: `V = s ω D X` with `s = ±1`. -/
theorem mode_bound_eq_iff {μ ω : ℝ} (hμ : 0 < μ) (hω : 0 < ω) (X V : ℝ × ℝ) :
    modeEnergy μ ω X V = ω * |modeJ μ X V| ↔
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ V = (s * ω * (D X).1, s * ω * (D X).2) := by
  simp only [modeJ, modeEnergy, nsq, eps, D]
  constructor
  · intro h
    rw [abs_mul, abs_of_pos hμ] at h
    rcases le_total 0 (X.1 * V.2 - X.2 * V.1) with hs | hs
    · rw [abs_of_nonneg hs] at h
      refine ⟨1, Or.inl rfl, ?_⟩
      have hsq : (V.1 + ω * X.2) ^ 2 + (V.2 - ω * X.1) ^ 2 = 0 := by
        have : μ / 2 * ((V.1 + ω * X.2) ^ 2 + (V.2 - ω * X.1) ^ 2) = 0 := by nlinarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact h'
      have e1 : V.1 + ω * X.2 = 0 := by nlinarith [sq_nonneg (V.1 + ω * X.2), sq_nonneg (V.2 - ω * X.1)]
      have e2 : V.2 - ω * X.1 = 0 := by nlinarith [sq_nonneg (V.1 + ω * X.2), sq_nonneg (V.2 - ω * X.1)]
      ext <;> simp <;> linarith
    · rw [abs_of_nonpos hs] at h
      refine ⟨-1, Or.inr rfl, ?_⟩
      have hsq : (V.1 - ω * X.2) ^ 2 + (V.2 + ω * X.1) ^ 2 = 0 := by
        have : μ / 2 * ((V.1 - ω * X.2) ^ 2 + (V.2 + ω * X.1) ^ 2) = 0 := by nlinarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact h'
      have e1 : V.1 - ω * X.2 = 0 := by nlinarith [sq_nonneg (V.1 - ω * X.2), sq_nonneg (V.2 + ω * X.1)]
      have e2 : V.2 + ω * X.1 = 0 := by nlinarith [sq_nonneg (V.1 - ω * X.2), sq_nonneg (V.2 + ω * X.1)]
      ext <;> simp <;> linarith
  · rintro ⟨s, hs, hV⟩
    have hV1 : V.1 = s * ω * (-X.2) := by rw [hV]
    have hV2 : V.2 = s * ω * X.1 := by rw [hV]
    have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    rw [hV1, hV2]
    have hJ' : μ * (X.1 * (s * ω * X.1) - X.2 * (s * ω * -X.2)) =
        s * (μ * ω * (X.1 ^ 2 + X.2 ^ 2)) := by ring
    rw [hJ', abs_mul]
    have habs : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    rw [habs, abs_of_nonneg (by positivity)]
    have e : (s * ω * -X.2) ^ 2 + (s * ω * X.1) ^ 2 = s ^ 2 * (ω ^ 2 * (X.1 ^ 2 + X.2 ^ 2)) := by
      ring
    rw [e, hs2]
    ring

/-! ## Summable modal data (Q262-273) -/

/-- `ω_n = nπv/L`. -/
noncomputable def om (v L : ℝ) (n : ℕ+) : ℝ := (n:ℝ) * π * v / L

/-- Modal Cauchy data of the electric wave at one clock reading, with summable modal energy. -/
structure ModalState (μ v L : ℝ) where
  X : ℕ+ → ℝ × ℝ
  V : ℕ+ → ℝ × ℝ
  summable : Summable fun n => modeEnergy μ (om v L n) (X n) (V n)

variable {μ v L : ℝ}

/-- `E_Q = Σ_n E_n`. -/
noncomputable def electricEnergy (x : ModalState μ v L) : ℝ :=
  ∑' n, modeEnergy μ (om v L n) (x.X n) (x.V n)

/-- `J_Q = Σ_n J_n` (absolutely convergent by `electric_energy_bound`). -/
noncomputable def electricJ (x : ModalState μ v L) : ℝ := ∑' n, modeJ μ (x.X n) (x.V n)

lemma om_pos (hv : 0 < v) (hL : 0 < L) (n : ℕ+) : 0 < om v L n := by
  unfold om; have : (0:ℝ) < n := by exact_mod_cast n.pos
  positivity

lemma om_ge (hv : 0 < v) (hL : 0 < L) (n : ℕ+) : om v L 1 ≤ om v L n := by
  unfold om
  have h1 : (1:ℕ) ≤ (n:ℕ) := n.pos
  have : (1:ℝ) ≤ n := by exact_mod_cast h1
  have h : 0 ≤ π * v / L := by positivity
  rw [show (n:ℝ) * π * v / L = n * (π * v / L) by ring, show ((1:ℕ+):ℝ) * π * v / L =
    1 * (π * v / L) by push_cast; ring]
  exact mul_le_mul_of_nonneg_right this h

lemma energy_nonneg (hμ : 0 ≤ μ) (ω : ℝ) (X V : ℝ × ℝ) : 0 ≤ modeEnergy μ ω X V := by
  unfold modeEnergy nsq; positivity

/-- `Q.SPECT`, Q270-273; D2 `electric_energy_bound`: on summable modal data the circulation sum
converges absolutely, `Σ|J_n| ≤ E_Q/ω₁`, and `E_Q ≥ ω₁|J_Q|`. -/
theorem electric_energy_bound (hμ : 0 < μ) (hv : 0 < v) (hL : 0 < L) (x : ModalState μ v L) :
    Summable (fun n => |modeJ μ (x.X n) (x.V n)|) ∧
      (∑' n, |modeJ μ (x.X n) (x.V n)|) ≤ electricEnergy x / om v L 1 ∧
      om v L 1 * |electricJ x| ≤ electricEnergy x := by
  have hω1 := om_pos hv hL 1
  have hle : ∀ n, |modeJ μ (x.X n) (x.V n)| ≤ modeEnergy μ (om v L n) (x.X n) (x.V n) / om v L 1 := by
    intro n
    rw [le_div_iff₀ hω1]
    calc |modeJ μ (x.X n) (x.V n)| * om v L 1 ≤ om v L n * |modeJ μ (x.X n) (x.V n)| := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (om_ge hv hL n) (abs_nonneg _)
      _ ≤ _ := mode_bound hμ.le (om v L n) _ _
  have hsum : Summable (fun n => |modeJ μ (x.X n) (x.V n)|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hle (x.summable.div_const _)
  refine ⟨hsum, ?_, ?_⟩
  · calc (∑' n, |modeJ μ (x.X n) (x.V n)|) ≤ ∑' n, modeEnergy μ (om v L n) (x.X n) (x.V n) / om v L 1 :=
          Summable.tsum_le_tsum hle hsum (x.summable.div_const _)
      _ = electricEnergy x / om v L 1 := by rw [tsum_div_const]; rfl
  · have h1 : |electricJ x| ≤ ∑' n, |modeJ μ (x.X n) (x.V n)| := by
      unfold electricJ
      have := norm_tsum_le_tsum_norm (f := fun n => modeJ μ (x.X n) (x.V n)) (by simpa using hsum)
      simpa using this
    have h2 : (∑' n, |modeJ μ (x.X n) (x.V n)|) ≤ electricEnergy x / om v L 1 :=
      calc (∑' n, |modeJ μ (x.X n) (x.V n)|) ≤ ∑' n, modeEnergy μ (om v L n) (x.X n) (x.V n) / om v L 1 :=
            Summable.tsum_le_tsum hle hsum (x.summable.div_const _)
        _ = electricEnergy x / om v L 1 := by rw [tsum_div_const]; rfl
    rw [← le_div_iff₀' hω1]
    exact h1.trans h2

/-- "First mode, circular polarisation of the sense of `J`": every mode `n ≠ 1` is empty and
`V₁ = s ω₁ D X₁` with `s = ±1`. -/
def FirstCircular (x : ModalState μ v L) : Prop :=
  (∀ n : ℕ+, n ≠ 1 → x.X n = 0 ∧ x.V n = 0) ∧
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      x.V 1 = (s * om v L 1 * (D (x.X 1)).1, s * om v L 1 * (D (x.X 1)).2)

/-- `Q.SPECT`, Q308; D2 `electric_equality_case`: at nonzero total circulation,
`E_Q = ω₁|J_Q|` exactly when the wave is the first mode, circularly polarised in the sense of
`J_Q`. -/
theorem electric_equality_case (hμ : 0 < μ) (hv : 0 < v) (hL : 0 < L) (x : ModalState μ v L)
    (hj : electricJ x ≠ 0) :
    electricEnergy x = om v L 1 * |electricJ x| ↔ FirstCircular x := by
  have hω1 := om_pos hv hL 1
  obtain ⟨hsum, -, hbound⟩ := electric_energy_bound hμ hv hL x
  -- pointwise `ω₁|J_n| ≤ E_n`
  have hpt : ∀ n, om v L 1 * |modeJ μ (x.X n) (x.V n)| ≤ modeEnergy μ (om v L n) (x.X n) (x.V n) :=
    fun n => (mul_le_mul_of_nonneg_right (om_ge hv hL n) (abs_nonneg _)).trans
      (mode_bound hμ.le (om v L n) _ _)
  have hJsum : HasSum (fun n => modeJ μ (x.X n) (x.V n)) (electricJ x) :=
    (hsum.of_abs).hasSum
  constructor
  · intro heq
    -- equality throughout forces `ω₁|J_n| = E_n` for every `n`
    have hall : ∀ n, om v L 1 * |modeJ μ (x.X n) (x.V n)| = modeEnergy μ (om v L n) (x.X n) (x.V n) := by
      by_contra hne
      push Not at hne
      obtain ⟨i, hi⟩ := hne
      have hlt : om v L 1 * |modeJ μ (x.X i) (x.V i)| < modeEnergy μ (om v L i) (x.X i) (x.V i) :=
        lt_of_le_of_ne (hpt i) hi
      have h1 : (∑' n, om v L 1 * |modeJ μ (x.X n) (x.V n)|) <
          ∑' n, modeEnergy μ (om v L n) (x.X n) (x.V n) :=
        Summable.tsum_lt_tsum (fun n => hpt n) hlt (hsum.mul_left _) x.summable
      have h2 : om v L 1 * |electricJ x| ≤ ∑' n, om v L 1 * |modeJ μ (x.X n) (x.V n)| := by
        rw [tsum_mul_left]
        apply mul_le_mul_of_nonneg_left _ hω1.le
        have := norm_tsum_le_tsum_norm (f := fun n => modeJ μ (x.X n) (x.V n)) (by simpa using hsum)
        simpa [electricJ] using this
      unfold electricEnergy at heq
      linarith
    -- modes above the first are empty
    have hhigh : ∀ n : ℕ+, n ≠ 1 → x.X n = 0 ∧ x.V n = 0 := by
      intro n hn
      have hgt : om v L 1 < om v L n := by
        unfold om
        have : (1:ℝ) < n := by
          have : 1 < (n:ℕ) := by
            rcases Nat.lt_or_ge 1 n with h | h
            · exact h
            · exfalso; apply hn; exact PNat.coe_eq_one_iff.1 (by have := n.pos; omega)
          exact_mod_cast this
        have h : 0 < π * v / L := by positivity
        rw [show (n:ℝ) * π * v / L = n * (π * v / L) by ring, show ((1:ℕ+):ℝ) * π * v / L =
          1 * (π * v / L) by push_cast; ring]
        exact mul_lt_mul_of_pos_right this h
      have hJn : modeJ μ (x.X n) (x.V n) = 0 := by
        have e1 := hall n
        have e2 := mode_bound hμ.le (om v L n) (x.X n) (x.V n)
        have : (om v L n - om v L 1) * |modeJ μ (x.X n) (x.V n)| ≤ 0 := by nlinarith
        have h0 : |modeJ μ (x.X n) (x.V n)| ≤ 0 := by
          by_contra hc; push Not at hc
          have := mul_pos (sub_pos.2 hgt) hc
          linarith
        exact abs_nonpos_iff.1 h0
      have hEn : modeEnergy μ (om v L n) (x.X n) (x.V n) = 0 := by rw [← hall n, hJn]; simp
      simp only [modeEnergy, nsq] at hEn
      have hωn := om_pos hv hL n
      have hs : (x.V n).1 ^ 2 + (x.V n).2 ^ 2 + om v L n ^ 2 * ((x.X n).1 ^ 2 + (x.X n).2 ^ 2) = 0 := by
        rcases mul_eq_zero.1 hEn with h | h
        · linarith
        · exact h
      have hω2 : 0 < om v L n ^ 2 := by positivity
      obtain ⟨a1, a2, a3, a4⟩ := four_sq_zero hω2 hs
      exact ⟨Prod.ext a3 a4, Prod.ext a1 a2⟩
    refine ⟨hhigh, ?_⟩
    -- the total circulation is that of the first mode
    have hJ1 : electricJ x = modeJ μ (x.X 1) (x.V 1) := by
      unfold electricJ
      rw [tsum_eq_single 1]
      intro n hn
      obtain ⟨h1, h2⟩ := hhigh n hn
      simp [modeJ, eps, h1, h2]
    have hne1 : modeJ μ (x.X 1) (x.V 1) ≠ 0 := hJ1 ▸ hj
    have he1 := hall 1
    exact (mode_bound_eq_iff hμ hω1 (x.X 1) (x.V 1)).1 he1.symm
  · rintro ⟨hhigh, s, hs, hV⟩
    have hJ1 : electricJ x = modeJ μ (x.X 1) (x.V 1) := by
      unfold electricJ
      rw [tsum_eq_single 1]
      intro n hn
      obtain ⟨h1, h2⟩ := hhigh n hn
      simp [modeJ, eps, h1, h2]
    have hE1 : electricEnergy x = modeEnergy μ (om v L 1) (x.X 1) (x.V 1) := by
      unfold electricEnergy
      rw [tsum_eq_single 1]
      intro n hn
      obtain ⟨h1, h2⟩ := hhigh n hn
      simp [modeEnergy, nsq, h1, h2]
    have hne1 : modeJ μ (x.X 1) (x.V 1) ≠ 0 := hJ1 ▸ hj
    rw [hJ1, hE1]
    exact (mode_bound_eq_iff hμ hω1 (x.X 1) (x.V 1)).2 ⟨s, hs, hV⟩

/-! ## The simultaneous rotation and the signed return (Q284-296) -/

lemma hasDerivAt_R (ψ : ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun ψ => R ψ x) (D (R ψ x)) ψ := by
  have h1 := (((hasDerivAt_cos ψ).mul_const x.1).sub ((hasDerivAt_sin ψ).mul_const x.2))
  have h2 := (((hasDerivAt_sin ψ).mul_const x.1).add ((hasDerivAt_cos ψ).mul_const x.2))
  have := h1.prodMk h2
  unfold R D
  convert this using 1
  ext <;> simp <;> ring

/-- `Q.TURN`, Q284-288: the canonical one-form `Θ = Σ_n P_n · dX_n` integrated along the
simultaneous rotation `ψ ↦ (R_ψ X_n, R_ψ P_n)`, `ψ ∈ [0, 2π]`. -/
noncomputable def canonicalTurnIntegral (x : ModalState μ v L) : ℝ :=
  ∫ ψ in (0:ℝ)..(2 * π), ∑' n, dot (R ψ (μ • x.V n)) (deriv (fun ψ => R ψ (x.X n)) ψ)

/-- `Q.TURN`, Q286-288; D2 `signed_turn_integral`: `∮Θ = 2π J_Q`. -/
theorem signed_turn_integral (x : ModalState μ v L) :
    canonicalTurnIntegral x = 2 * π * electricJ x := by
  have hpt : ∀ ψ, (∑' n, dot (R ψ (μ • x.V n)) (deriv (fun ψ => R ψ (x.X n)) ψ)) = electricJ x := by
    intro ψ
    unfold electricJ
    congr 1; funext n
    rw [(hasDerivAt_R ψ (x.X n)).deriv]
    have : dot (R ψ (μ • x.V n)) (D (R ψ (x.X n))) = eps (R ψ (x.X n)) (R ψ (μ • x.V n)) := by
      simp only [dot, D, eps]; ring
    rw [this, eps_R]
    simp only [modeJ, eps, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  unfold canonicalTurnIntegral
  simp_rw [hpt]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- `exp(iθ) = 1 ⟺ θ ∈ 2πℤ` for real `θ`. -/
lemma exp_ofReal_mul_I_eq_one (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = 1 ↔ ∃ m : ℤ, (m:ℝ) * (2 * π) = θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, Complex.one_re, Complex.one_im]
  simp only [mul_zero, sub_zero, mul_one, add_zero, zero_add]
  constructor
  · rintro ⟨hc, -⟩; exact (Real.cos_eq_one_iff θ).1 hc
  · rintro ⟨m, hm⟩
    subst hm
    refine ⟨Real.cos_int_mul_two_pi m, ?_⟩
    rw [show (m:ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring]
    exact Real.sin_int_mul_pi _

/-- `Q.TURN`, Q292; D2 `signed_return_iff`: `exp(i 2π J/s) = 1 ⟺ J/s ∈ ℤ`. -/
theorem signed_return_iff (J s : ℝ) (hs : 0 < s) :
    Complex.exp (((2 * π * J / s : ℝ) : ℂ) * Complex.I) = 1 ↔ ∃ m : ℤ, J = (m:ℝ) * s := by
  rw [exp_ofReal_mul_I_eq_one]
  have hpi : 0 < 2 * π := by positivity
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    field_simp at hm
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm]; field_simp

/-- `Q.TURN`, Q292-296: with the whole-turn comparison applied to the complete wave (`Qturn`,
CU-P11, UNTRACED) the phase `exp(i∮Θ/s_*)` returns exactly at `J_Q ∈ s_*ℤ`, and with electric P5
(`q = κ J_Q`, `κ > 0`, UNTRACED) exactly at `q ∈ Δℤ`, `Δ = κ s_*`. -/
theorem whole_turn_charge (x : ModalState μ v L) (s κ q : ℝ) (hs : 0 < s) (hκ : 0 < κ)
    (P5 : q = κ * electricJ x) :
    (Complex.exp (((canonicalTurnIntegral x / s : ℝ) : ℂ) * Complex.I) = 1 ↔
      ∃ m : ℤ, electricJ x = (m:ℝ) * s) ∧
    ((∃ m : ℤ, electricJ x = (m:ℝ) * s) ↔ ∃ m : ℤ, q = (m:ℝ) * (κ * s)) := by
  refine ⟨?_, ?_⟩
  · rw [signed_turn_integral, show 2 * π * electricJ x / s = 2 * π * electricJ x / s from rfl]
    exact signed_return_iff _ s hs
  · constructor
    · rintro ⟨m, hm⟩; exact ⟨m, by rw [P5, hm]; ring⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [P5] at hm
      have : κ * electricJ x = κ * ((m:ℝ) * s) := by rw [hm]; ring
      exact mul_left_cancel₀ hκ.ne' this

/-- Q333: a lone `+1/3` has phase multiplier `−1/2 + i√3/2`, a lone `+2/3` has `−1/2 − i√3/2`;
neither equals `1`. -/
theorem third_phase_multipliers :
    Complex.exp (((2 * π * (1 / 3) : ℝ) : ℂ) * Complex.I) = -1 / 2 + (√3 / 2 : ℝ) * Complex.I ∧
      Complex.exp (((2 * π * (2 / 3) : ℝ) : ℂ) * Complex.I) = -1 / 2 - (√3 / 2 : ℝ) * Complex.I ∧
      Complex.exp (((2 * π * (1 / 3) : ℝ) : ℂ) * Complex.I) ≠ 1 ∧
      Complex.exp (((2 * π * (2 / 3) : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  have c1 : cos (2 * π * (1 / 3)) = -1 / 2 := by
    rw [show 2 * π * (1 / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have s1 : sin (2 * π * (1 / 3)) = √3 / 2 := by
    rw [show 2 * π * (1 / 3) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have c2 : cos (2 * π * (2 / 3)) = -1 / 2 := by
    rw [show 2 * π * (2 / 3) = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have s2 : sin (2 * π * (2 / 3)) = -(√3 / 2) := by
    rw [show 2 * π * (2 / 3) = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have e1 : Complex.exp (((2 * π * (1 / 3) : ℝ) : ℂ) * Complex.I) =
      -1 / 2 + (√3 / 2 : ℝ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, c1, s1]; push_cast; ring
  have e2 : Complex.exp (((2 * π * (2 / 3) : ℝ) : ℂ) * Complex.I) =
      -1 / 2 - (√3 / 2 : ℝ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, c2, s2]; push_cast; ring
  refine ⟨e1, e2, ?_, ?_⟩
  · rw [e1]; intro h
    have := congrArg Complex.re h
    simp at this; norm_num at this
  · rw [e2]; intro h
    have := congrArg Complex.re h
    simp at this; norm_num at this

/-! ## Free evolution of the modal data (Q250-252, "the convergent modal argument") -/

/-- Free evolution of one mode for clock time `τ`. -/
noncomputable def evolveMode (ω τ : ℝ) (X V : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((cos (ω * τ) * X.1 + sin (ω * τ) / ω * V.1, cos (ω * τ) * X.2 + sin (ω * τ) / ω * V.2),
   (-(ω * sin (ω * τ)) * X.1 + cos (ω * τ) * V.1, -(ω * sin (ω * τ)) * X.2 + cos (ω * τ) * V.2))

/-- Free evolution preserves each modal energy and circulation. -/
theorem evolveMode_invariants {μ ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) (X V : ℝ × ℝ) :
    modeEnergy μ ω (evolveMode ω τ X V).1 (evolveMode ω τ X V).2 = modeEnergy μ ω X V ∧
      modeJ μ (evolveMode ω τ X V).1 (evolveMode ω τ X V).2 = modeJ μ X V := by
  have hp := sin_sq_add_cos_sq (ω * τ)
  have h : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
  constructor
  · simp only [modeEnergy, nsq, evolveMode, div_eq_mul_inv]
    linear_combination (μ / 2 * (V.1 ^ 2 + V.2 ^ 2 + ω ^ 2 * (X.1 ^ 2 + X.2 ^ 2))) * hp +
      (μ / 2 * (sin (ω * τ) ^ 2 * (V.1 ^ 2 + V.2 ^ 2) * (ω * ω⁻¹ + 1) +
        2 * ω * cos (ω * τ) * sin (ω * τ) * (X.1 * V.1 + X.2 * V.2))) * h
  · simp only [modeJ, eps, evolveMode, div_eq_mul_inv]
    linear_combination (μ * (X.1 * V.2 - X.2 * V.1)) * hp +
      (μ * sin (ω * τ) ^ 2 * (X.1 * V.2 - X.2 * V.1)) * h

/-- Q250-252: under free evolution every summable modal state stays summable, and `E_Q`, `J_Q`
are unchanged (finite-energy form of `J̇_Q = 0`). -/
theorem free_evolution_conserves (hv : 0 < v) (hL : 0 < L) (x : ModalState μ v L) (τ : ℝ) :
    ∃ y : ModalState μ v L,
      (∀ n, y.X n = (evolveMode (om v L n) τ (x.X n) (x.V n)).1 ∧
        y.V n = (evolveMode (om v L n) τ (x.X n) (x.V n)).2) ∧
      electricEnergy y = electricEnergy x ∧ electricJ y = electricJ x := by
  have hE : ∀ n, modeEnergy μ (om v L n) (evolveMode (om v L n) τ (x.X n) (x.V n)).1
      (evolveMode (om v L n) τ (x.X n) (x.V n)).2 = modeEnergy μ (om v L n) (x.X n) (x.V n) :=
    fun n => (evolveMode_invariants (om_pos hv hL n).ne' τ _ _).1
  have hJ : ∀ n, modeJ μ (evolveMode (om v L n) τ (x.X n) (x.V n)).1
      (evolveMode (om v L n) τ (x.X n) (x.V n)).2 = modeJ μ (x.X n) (x.V n) :=
    fun n => (evolveMode_invariants (om_pos hv hL n).ne' τ _ _).2
  refine ⟨⟨fun n => (evolveMode (om v L n) τ (x.X n) (x.V n)).1,
    fun n => (evolveMode (om v L n) τ (x.X n) (x.V n)).2, ?_⟩, fun n => ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp_rw [hE]; exact x.summable
  · unfold electricEnergy; simp_rw [hE]
  · unfold electricJ; simp_rw [hJ]

end Patterns.Analysis.Electric

/-! ## Axiom audit -/

#print axioms Patterns.Analysis.Electric.eps_R
#print axioms Patterns.Analysis.Electric.oscillator_invariants
#print axioms Patterns.Analysis.Electric.mode_bound
#print axioms Patterns.Analysis.Electric.mode_bound_eq_iff
#print axioms Patterns.Analysis.Electric.electric_energy_bound
#print axioms Patterns.Analysis.Electric.electric_equality_case
#print axioms Patterns.Analysis.Electric.signed_turn_integral
#print axioms Patterns.Analysis.Electric.signed_return_iff
#print axioms Patterns.Analysis.Electric.whole_turn_charge
#print axioms Patterns.Analysis.Electric.third_phase_multipliers
#print axioms Patterns.Analysis.Electric.evolveMode_invariants
#print axioms Patterns.Analysis.Electric.free_evolution_conserves
