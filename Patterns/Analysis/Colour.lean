import Mathlib

/-!
# Patterns.Analysis.Colour (agent B, LEAN-2B)

The twisted colour loop (C).

Contract claims (LEAN-1, B5): `C.VAR` power difference of opposite drives (C352-355), `C.SPECT`
(C331-369: reduction to the ordinary circle, half-integral harmonics, frequency, forward and
inverse coefficients, directional sums, isometry under free evolution, the complete fibre at fixed
`e, j`), `C.LIFT` (C390-405, C428-443: fixed-action range, chart forms and their integral, the leaf
reading `J = hI cos ϑ`, the registered overlap, no least positive action, the return criterion).
D2 signatures `twisted_reconstruction`, `colour_fibre`, `colour_fixed_action`, `chart_period`.

Coefficient carrier.  Half-integral harmonics `m = k + ½`, `k ∈ ℤ`; the reflection `m ↦ −m` is
`k ↦ −k − 1`; `ω_k = ν|k + ½|`.  A coefficient family `a : ℤ → ℂ` has mode energy
`E_k = M ω_k² |a_k|²`, cycle action `I_k = M ω_k |a_k|²` and signed reading
`J_k = M ω_k m_k |a_k|²` (C365-367, C390-394).  The identification of these sums with the
function-space integrals of C343-347 on `H¹_tw × L²_tw` is the readiness-C bridge
`W.TRACE.QCFIGE`; here the statements are on the coefficient carrier.

Physical premises: `C0` (CC-P01/P02, L2 UNTRACED) selects the Form; `Cread` (CC-P04, UNTRACED)
identifies the reading of a tagged whole and is not used by any theorem here; `Cprep` (CC-P05,
UNTRACED) chooses the worked preparations, which enter only as explicit data.
-/

namespace Patterns.Analysis.Colour

open Real Complex Set Filter Topology

/-! ## Complex phases -/

lemma exp_mul_I_eq_one_iff (θ : ℝ) :
    Complex.exp ((θ : ℂ) * I) = 1 ↔ Real.cos θ = 1 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, Complex.one_re, Complex.one_im, mul_zero,
    sub_zero, mul_one, add_zero, zero_add]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have := Real.sin_sq_add_cos_sq θ
    rw [h] at this
    nlinarith [sq_nonneg (Real.sin θ)]

lemma exp_mul_I_eq_neg_one_iff (θ : ℝ) :
    Complex.exp ((θ : ℂ) * I) = -1 ↔ Real.cos θ = -1 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
    Complex.one_im, mul_zero, sub_zero, mul_one, add_zero, zero_add, neg_zero]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have := Real.sin_sq_add_cos_sq θ
    rw [h] at this
    nlinarith [sq_nonneg (Real.sin θ)]

/-! ## Reduction to the ordinary circle and the half-integral harmonics (C331) -/

/-- C331: multiplication by `e^{−iθ/2}` takes a twisted function to a `2π`-periodic one,
preserving the modulus at every point; multiplication by `e^{iθ/2}` inverts it. -/
theorem twisted_to_periodic (w : ℝ → ℂ) (hw : ∀ θ, w (θ + 2 * π) = -w θ) :
    (∀ θ, Complex.exp (-(((θ + 2 * π) / 2 : ℝ) : ℂ) * I) * w (θ + 2 * π) =
      Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) * w θ) ∧
    (∀ θ, ‖Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) * w θ‖ = ‖w θ‖) ∧
    (∀ θ, Complex.exp (((θ / 2 : ℝ) : ℂ) * I) * (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) * w θ) =
      w θ) := by
  refine ⟨fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
  · rw [hw θ, show -(((θ + 2 * π) / 2 : ℝ) : ℂ) * I = -((θ / 2 : ℝ) : ℂ) * I + -(π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  · rw [norm_mul, show -((θ / 2 : ℝ) : ℂ) * I = ((-(θ / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [← mul_assoc, ← Complex.exp_add]
    simp

/-- C331: a harmonic `e^{imθ}` (`m` real) has the twisted return `e^{im(θ+2π)} = −e^{imθ}` exactly
when `e^{2πim} = −1`, i.e. exactly when `m ∈ ℤ + ½`. -/
theorem harmonic_twisted_iff (m : ℝ) :
    (∀ θ : ℝ, Complex.exp (((m * (θ + 2 * π) : ℝ) : ℂ) * I) =
      -Complex.exp (((m * θ : ℝ) : ℂ) * I)) ↔ ∃ k : ℤ, m = k + 1 / 2 := by
  have key : Complex.exp (((m * (2 * π) : ℝ) : ℂ) * I) = -1 ↔ ∃ k : ℤ, m = k + 1 / 2 := by
    rw [exp_mul_I_eq_neg_one_iff]
    constructor
    · intro hc
      obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 hc
      refine ⟨k, ?_⟩
      have hpi : 0 < 2 * π := by positivity
      have h' : (m - (k + 1 / 2)) * (2 * π) = 0 := by linarith
      have := (mul_eq_zero.1 h').resolve_right hpi.ne'
      linarith
    · rintro ⟨k, rfl⟩
      rw [show ((k:ℝ) + 1 / 2) * (2 * π) = π + k * (2 * π) by ring, Real.cos_add,
        Real.cos_int_mul_two_pi,
        show (k:ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi]
      simp
  rw [← key]
  constructor
  · intro h
    have := h 0
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, zero_add] at this
    exact this
  · intro h θ
    rw [show ((m * (θ + 2 * π) : ℝ) : ℂ) * I = ((m * θ : ℝ) : ℂ) * I +
      ((m * (2 * π) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_add, h]
    ring

/-- C331: "Substitution in the free equation gives `ω_m = ν|m|`": for `ω, ν ≥ 0`, the condition
`ω² = ν² m²` produced by the substitution is equivalent to `ω = ν|m|`. -/
theorem harmonic_frequency (m ω ν : ℝ) (hω : 0 ≤ ω) (hν : 0 ≤ ν) :
    ω ^ 2 = ν ^ 2 * m ^ 2 ↔ ω = ν * |m| := by
  have e : ν ^ 2 * m ^ 2 = (ν * |m|) ^ 2 := by rw [mul_pow, sq_abs]
  rw [e]
  constructor
  · intro h
    have h0 : 0 ≤ ν * |m| := mul_nonneg hν (abs_nonneg _)
    nlinarith [sq_nonneg (ω - ν * |m|), sq_nonneg (ω + ν * |m|)]
  · intro h; rw [h]

/-! ## Forward and inverse coefficients (C333-339) -/

/-- `ω_k = ν|k + ½|`. -/
noncomputable def om (ν : ℝ) (k : ℤ) : ℝ := ν * |(k:ℝ) + 1 / 2|

/-- The reflection `m ↦ −m` on the index: `k ↦ −k − 1`. -/
def refl (k : ℤ) : ℤ := -k - 1

lemma om_refl (ν : ℝ) (k : ℤ) : om ν (refl k) = om ν k := by
  unfold om refl
  push_cast
  rw [show -(k:ℝ) - 1 + 1 / 2 = -((k:ℝ) + 1 / 2) by ring, abs_neg]

lemma half_ne (k : ℤ) : (k:ℝ) + 1 / 2 ≠ 0 := by
  intro h
  have : ((2 * k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast this
  omega

lemma om_pos {ν : ℝ} (hν : 0 < ν) (k : ℤ) : 0 < om ν k :=
  mul_pos hν (abs_pos.2 (half_ne k))

/-- Twisted Cauchy data on the coefficient carrier: displacement and velocity coefficients with the
reality conditions `ŵ_{−m} = conj ŵ_m`, `p̂_{−m} = conj p̂_m` of a real wave. -/
structure TwistedData where
  w : ℤ → ℂ
  p : ℤ → ℂ
  real_w : ∀ k, w (refl k) = starRingEnd ℂ (w k)
  real_p : ∀ k, p (refl k) = starRingEnd ℂ (p k)

/-- C335: `a_m = (ŵ_m + i p̂_m/ω_m)/√2`. -/
noncomputable def directedCoefficients (ν : ℝ) (x : TwistedData) (k : ℤ) : ℂ :=
  (x.w k + I * x.p k / (om ν k : ℂ)) / (Real.sqrt 2 : ℂ)

/-- C336-337: `ŵ_m = (a_m + ā_{−m})/√2`, `p̂_m = −iω_m(a_m − ā_{−m})/√2`. -/
noncomputable def synthTwisted (ν : ℝ) (a : ℤ → ℂ) : (ℤ → ℂ) × (ℤ → ℂ) :=
  (fun k => (a k + starRingEnd ℂ (a (refl k))) / (Real.sqrt 2 : ℂ),
   fun k => -I * (om ν k : ℂ) * (a k - starRingEnd ℂ (a (refl k))) / (Real.sqrt 2 : ℂ))

/-- `C.SPECT`, C335-340; D2 `twisted_reconstruction`: "The inverse follows by conjugating the
definition at `−m` and using reality." -/
theorem twisted_reconstruction {ν : ℝ} (hν : 0 < ν) (x : TwistedData) :
    synthTwisted ν (directedCoefficients ν x) = (x.w, x.p) := by
  have h2' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hcs : starRingEnd ℂ (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hI := Complex.I_sq
  ext k
  · simp only [synthTwisted, directedCoefficients]
    have homne : (om ν k : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; exact (om_pos hν k).ne'
    rw [map_div₀, map_add, map_div₀, map_mul, Complex.conj_I, hcs, Complex.conj_ofReal,
      x.real_w, x.real_p, om_refl, Complex.conj_conj, Complex.conj_conj]
    field_simp
    linear_combination (-(x.w k * (om ν k : ℂ))) * h2'
  · simp only [synthTwisted, directedCoefficients]
    have homne : (om ν k : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; exact (om_pos hν k).ne'
    rw [map_div₀, map_add, map_div₀, map_mul, Complex.conj_I, hcs, Complex.conj_ofReal,
      x.real_w, x.real_p, om_refl, Complex.conj_conj, Complex.conj_conj]
    field_simp
    linear_combination (-2 * x.p k) * hI - x.p k * h2'

/-! ## The coefficient carrier: energy, action and reading (C363-369, C390-394) -/

/-- `m_k = k + ½`. -/
noncomputable def mh (k : ℤ) : ℝ := (k:ℝ) + 1 / 2

lemma abs_mh_ge (k : ℤ) : 1 / 2 ≤ |mh k| := by
  unfold mh
  rcases le_or_gt 0 k with h | h
  · have : (0:ℝ) ≤ k := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have h' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]; linarith

/-- Finite-energy coefficient families. -/
structure FEModes (ν M : ℝ) where
  a : ℤ → ℂ
  summable : Summable fun k => M * om ν k ^ 2 * ‖a k‖ ^ 2

variable {ν M : ℝ}

/-- `E = Σ_m M ω_m² |a_m|²` (C365). -/
noncomputable def energy (x : FEModes ν M) : ℝ := ∑' k, M * om ν k ^ 2 * ‖x.a k‖ ^ 2

/-- `J = Σ_m M ω_m m |a_m|²` (C367). -/
noncomputable def reading (x : FEModes ν M) : ℝ := ∑' k, M * om ν k * mh k * ‖x.a k‖ ^ 2

/-- `I = Σ_m |b_m|²`, `b_m = √(M ω_m) a_m`, i.e. `I = Σ_m M ω_m |a_m|²` (C392). -/
noncomputable def action (x : FEModes ν M) : ℝ := ∑' k, M * om ν k * ‖x.a k‖ ^ 2

/-- `E₊ = Σ_{m > 0} E_m`. -/
noncomputable def energyPlus (x : FEModes ν M) : ℝ :=
  ∑' k, if 0 ≤ k then M * om ν k ^ 2 * ‖x.a k‖ ^ 2 else 0

/-- `E₋ = Σ_{m < 0} E_m`. -/
noncomputable def energyMinus (x : FEModes ν M) : ℝ :=
  ∑' k, if 0 ≤ k then 0 else M * om ν k ^ 2 * ‖x.a k‖ ^ 2

lemma term_nonneg (hM : 0 ≤ M) (k : ℤ) (z : ℂ) : 0 ≤ M * om ν k ^ 2 * ‖z‖ ^ 2 := by positivity

/-- `ν ω_k m_k = ± ω_k²` with the sign of `m_k`. -/
lemma ν_om_mh (k : ℤ) :
    ν * om ν k * mh k = (if 0 ≤ k then om ν k ^ 2 else -(om ν k ^ 2)) := by
  unfold om mh
  split_ifs with h
  · have : (0:ℝ) ≤ k := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; ring
  · have h' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]; ring

lemma summable_plus (hM : 0 ≤ M) (x : FEModes ν M) :
    Summable fun k => if 0 ≤ k then M * om ν k ^ 2 * ‖x.a k‖ ^ 2 else 0 :=
  Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact term_nonneg hM k _; exact le_rfl])
    (fun k => by split_ifs <;> [exact le_rfl; exact term_nonneg hM k _]) x.summable

lemma summable_minus (hM : 0 ≤ M) (x : FEModes ν M) :
    Summable fun k => if 0 ≤ k then 0 else M * om ν k ^ 2 * ‖x.a k‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_rfl; exact term_nonneg hM k _])
    (fun k => by split_ifs <;> [exact term_nonneg hM k _; exact le_rfl]) x.summable

/-- C361-367: `E = E₊ + E₋` and `ν J = E₊ − E₋` on the coefficient carrier. -/
theorem directional_sums (hM : 0 ≤ M) (x : FEModes ν M) :
    energy x = energyPlus x + energyMinus x ∧ ν * reading x = energyPlus x - energyMinus x := by
  have sp := summable_plus hM x
  have sm := summable_minus hM x
  constructor
  · unfold energy energyPlus energyMinus
    rw [← sp.tsum_add sm]
    congr 1; funext k; split_ifs <;> ring
  · unfold reading energyPlus energyMinus
    rw [← tsum_mul_left, ← sp.tsum_sub sm]
    congr 1; funext k
    have := ν_om_mh (ν := ν) k
    rw [show ν * (M * om ν k * mh k * ‖x.a k‖ ^ 2) = M * (ν * om ν k * mh k) * ‖x.a k‖ ^ 2 by ring,
      this]
    split_ifs <;> ring

/-- C369: free evolution multiplies each coefficient by the unit phase `e^{−iω_mτ}`; it preserves
every mode energy, hence the energy norm of the difference of two preparations, at every clock
reading. -/
theorem free_evolution_isometry (τ : ℝ) (a b : ℤ → ℂ) (k : ℤ) :
    M * om ν k ^ 2 * ‖Complex.exp (-((om ν k * τ : ℝ) : ℂ) * I) * a k -
      Complex.exp (-((om ν k * τ : ℝ) : ℂ) * I) * b k‖ ^ 2 = M * om ν k ^ 2 * ‖a k - b k‖ ^ 2 := by
  rw [← mul_sub, norm_mul, show -((om ν k * τ : ℝ) : ℂ) * I = ((-(om ν k * τ) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ## The complete fibre at fixed `e, j` (C375-388) -/

/-- The directional allocations of C384: nonnegative directional energies `ep, em`, complex unit
vectors `zp` (supported on `m > 0`) and `zm` (supported on `m < 0`) with
`a_m = √e_± z^±_m / (√M ω_m)`.  Relative phases are arbitrary; an unoccupied direction
(`e_± = 0`) has zero coefficients. -/
def directionalAllocations (ν M ep em : ℝ) : Set (FEModes ν M) :=
  {x | 0 ≤ ep ∧ 0 ≤ em ∧ ∃ zp zm : ℤ → ℂ,
    (∀ k, k < 0 → zp k = 0) ∧ (∀ k, 0 ≤ k → zm k = 0) ∧
    HasSum (fun k => ‖zp k‖ ^ 2) 1 ∧ HasSum (fun k => ‖zm k‖ ^ 2) 1 ∧
    ∀ k, x.a k = (if 0 ≤ k then (Real.sqrt ep : ℂ) * zp k else (Real.sqrt em : ℂ) * zm k) /
      ((Real.sqrt M * om ν k : ℝ) : ℂ)}

/-- One direction of the fibre: normalising the coefficients of an occupied direction recovers a
unit vector carrying their phases; an unoccupied direction has zero coefficients. -/
lemma direction_vector (hν : 0 < ν) (hM : 0 < M) (x : FEModes ν M) (P : ℤ → Prop)
    [DecidablePred P] (k₀ : ℤ) (hk₀ : P k₀) (S : ℝ)
    (hS : HasSum (fun k => if P k then M * om ν k ^ 2 * ‖x.a k‖ ^ 2 else 0) S) :
    ∃ z : ℤ → ℂ, (∀ k, ¬ P k → z k = 0) ∧ HasSum (fun k => ‖z k‖ ^ 2) 1 ∧
      ∀ k, P k → x.a k = (Real.sqrt S : ℂ) * z k / ((Real.sqrt M * om ν k : ℝ) : ℂ) := by
  have hnn : ∀ k, 0 ≤ (if P k then M * om ν k ^ 2 * ‖x.a k‖ ^ 2 else 0) := fun k => by
    split_ifs <;> [exact term_nonneg hM.le k _; exact le_rfl]
  have hS0 : 0 ≤ S := hS.nonneg hnn
  have hden : ∀ k, 0 < Real.sqrt M * om ν k := fun k => mul_pos (Real.sqrt_pos.2 hM) (om_pos hν k)
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · refine ⟨fun k => if k = k₀ then 1 else 0, fun k hk => ?_, ?_, fun k hk => ?_⟩
    · have : k ≠ k₀ := fun h => hk (h ▸ hk₀)
      simp [this]
    · have : (fun k => ‖(if k = k₀ then (1:ℂ) else 0)‖ ^ 2) = fun k => if k = k₀ then 1 else 0 := by
        funext k; split_ifs <;> simp
      rw [this]; exact hasSum_ite_eq k₀ 1
    · rw [← h0] at hS
      have hall := (hasSum_zero_iff_of_nonneg hnn).1 hS
      have := congrFun hall k
      simp only [hk, ite_true, Pi.zero_apply] at this
      have hpos' : 0 < M * om ν k ^ 2 := by have := om_pos hν k; positivity
      have hn : ‖x.a k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hpos'.ne'
        · exact h
      rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hn), ← h0, Real.sqrt_zero]
      simp
  · refine ⟨fun k => if P k then x.a k * ((Real.sqrt M * om ν k / Real.sqrt S : ℝ) : ℂ) else 0,
      fun k hk => by simp [hk], ?_, fun k hk => ?_⟩
    · have e : (fun k => ‖(if P k then x.a k * ((Real.sqrt M * om ν k / Real.sqrt S : ℝ) : ℂ)
          else 0)‖ ^ 2) = fun k => (if P k then M * om ν k ^ 2 * ‖x.a k‖ ^ 2 else 0) / S := by
        funext k
        split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, mul_pow,
            Real.sq_sqrt hM.le, Real.sq_sqrt hpos.le]
          ring
        · simp
      rw [e, show (1:ℝ) = S / S from (div_self hpos.ne').symm]
      exact hS.div_const S
    · simp only [hk, ite_true]
      have hsq : ((Real.sqrt S : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 hpos).ne'
      have hd : ((Real.sqrt M * om ν k : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]; exact (hden k).ne'
      rw [eq_div_iff hd]
      have : ((Real.sqrt S : ℝ) : ℂ) * (x.a k * ((Real.sqrt M * om ν k / Real.sqrt S : ℝ) : ℂ)) =
          x.a k * ((Real.sqrt M * om ν k : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, mul_comm, mul_assoc, div_mul_cancel₀ _ hsq]
      exact this.symm

/-- `C.SPECT`, C375-388; D2 `colour_fibre`: at fixed energy `e` and signed reading `j`, the
finite-energy coefficient families are exactly the directional allocations with
`e_± = (e ± νj)/2`. -/
theorem colour_fibre (hν : 0 < ν) (hM : 0 < M) (e j : ℝ) :
    {x : FEModes ν M | energy x = e ∧ reading x = j} =
      directionalAllocations ν M ((e + ν * j) / 2) ((e - ν * j) / 2) := by
  ext x
  have hd := directional_sums hM.le x
  have sp := summable_plus hM.le x
  have sm := summable_minus hM.le x
  have hden : ∀ k, 0 < Real.sqrt M * om ν k := fun k => mul_pos (Real.sqrt_pos.2 hM) (om_pos hν k)
  constructor
  · rintro ⟨hE, hJ⟩
    have hplus : energyPlus x = (e + ν * j) / 2 := by rw [← hE, ← hJ]; linarith [hd.1, hd.2]
    have hminus : energyMinus x = (e - ν * j) / 2 := by rw [← hE, ← hJ]; linarith [hd.1, hd.2]
    have hSp : HasSum (fun k => if 0 ≤ k then M * om ν k ^ 2 * ‖x.a k‖ ^ 2 else 0)
        ((e + ν * j) / 2) := hplus ▸ sp.hasSum
    have hfun : (fun k => if ¬ 0 ≤ k then M * om ν k ^ 2 * ‖x.a k‖ ^ 2 else 0) =
        fun k => if 0 ≤ k then 0 else M * om ν k ^ 2 * ‖x.a k‖ ^ 2 := by
      funext k; by_cases hk : 0 ≤ k <;> simp [hk]
    have hSm : HasSum (fun k => if ¬ 0 ≤ k then M * om ν k ^ 2 * ‖x.a k‖ ^ 2 else 0)
        ((e - ν * j) / 2) := by rw [hfun]; exact hminus ▸ sm.hasSum
    obtain ⟨zp, hzp0, hzp1, hzp2⟩ := direction_vector hν hM x (fun k => 0 ≤ k) 0 le_rfl _ hSp
    obtain ⟨zm, hzm0, hzm1, hzm2⟩ :=
      direction_vector hν hM x (fun k => ¬ 0 ≤ k) (-1) (by omega) _ hSm
    have nn1 : ∀ k, 0 ≤ (if 0 ≤ k then M * om ν k ^ 2 * ‖x.a k‖ ^ 2 else 0) := fun k => by
      split_ifs <;> [exact term_nonneg hM.le k _; exact le_rfl]
    have nn2 : ∀ k, 0 ≤ (if ¬ 0 ≤ k then M * om ν k ^ 2 * ‖x.a k‖ ^ 2 else 0) := fun k => by
      split_ifs <;> first | exact le_rfl | exact term_nonneg hM.le k _
    refine ⟨hSp.nonneg nn1, hSm.nonneg nn2, zp, zm, fun k hk => hzp0 k (by omega),
      fun k hk => hzm0 k (by omega), hzp1, hzm1, fun k => ?_⟩
    split_ifs with hk
    · exact hzp2 k hk
    · exact hzm2 k hk
  · rintro ⟨hep, hem, zp, zm, hzp0, hzm0, hzp1, hzm1, hrep⟩
    have hterm : ∀ k, M * om ν k ^ 2 * ‖x.a k‖ ^ 2 =
        if 0 ≤ k then (e + ν * j) / 2 * ‖zp k‖ ^ 2 else (e - ν * j) / 2 * ‖zm k‖ ^ 2 := by
      intro k
      rw [hrep k]
      have hdk := hden k
      have hωk : om ν k ≠ 0 := (om_pos hν k).ne'
      have hMs : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
      split_ifs
      · rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hdk, div_pow, mul_pow,
          mul_pow, Real.sq_sqrt hep, Real.sq_sqrt hM.le]
        field_simp
      · rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hdk, div_pow, mul_pow,
          mul_pow, Real.sq_sqrt hem, Real.sq_sqrt hM.le]
        field_simp
    have hplus : energyPlus x = (e + ν * j) / 2 := by
      unfold energyPlus
      have : (fun k => if 0 ≤ k then M * om ν k ^ 2 * ‖x.a k‖ ^ 2 else 0) =
          fun k => (e + ν * j) / 2 * ‖zp k‖ ^ 2 := by
        funext k
        split_ifs with hk
        · rw [hterm k, ite_eq_left hk]
        · rw [hzp0 k (by omega)]; simp
      rw [this, tsum_mul_left, hzp1.tsum_eq, mul_one]
    have hminus : energyMinus x = (e - ν * j) / 2 := by
      unfold energyMinus
      have : (fun k => if 0 ≤ k then 0 else M * om ν k ^ 2 * ‖x.a k‖ ^ 2) =
          fun k => (e - ν * j) / 2 * ‖zm k‖ ^ 2 := by
        funext k
        split_ifs with hk
        · rw [hzm0 k hk]; simp
        · rw [hterm k, ite_eq_right hk]
      rw [this, tsum_mul_left, hzm1.tsum_eq, mul_one]
    refine ⟨by rw [hd.1, hplus, hminus]; ring, ?_⟩
    have h2 := hd.2
    rw [hplus, hminus] at h2
    have h3 : ν * (reading x - j) = 0 := by linarith
    have := (mul_eq_zero.1 h3).resolve_left hν.ne'
    linarith

/-! ## The fixed-action range (C390-395) -/

lemma om_of_nonneg (ν : ℝ) {k : ℤ} (hk : 0 ≤ k) : om ν k = ν * ((k:ℝ) + 1 / 2) := by
  have h0 : (0:ℝ) ≤ k := by exact_mod_cast hk
  unfold om; rw [abs_of_nonneg (by linarith)]

lemma mh_refl (k : ℤ) : mh (refl k) = -mh k := by unfold mh refl; push_cast; ring

/-- `C.LIFT`, C390-395; D2 `colour_fixed_action`: at specified cycle action `I > 0`, a
finite-energy family with action `I`, energy `e` and reading `j` exists exactly when
`e ≥ νI/2` and `e ≥ ν|j|`. -/
theorem colour_fixed_action (hν : 0 < ν) (hM : 0 < M) (I e j : ℝ) (hI : 0 < I) :
    (∃ x : FEModes ν M, action x = I ∧ energy x = e ∧ reading x = j) ↔
      ν * I / 2 ≤ e ∧ ν * |j| ≤ e := by
  have hω := om_pos (ν := ν) hν
  constructor
  · rintro ⟨x, hIx, hEx, hJx⟩
    have hIk : ∀ k, M * om ν k * ‖x.a k‖ ^ 2 ≤ (2 / ν) * (M * om ν k ^ 2 * ‖x.a k‖ ^ 2) := by
      intro k
      have h1 : 1 / 2 ≤ |mh k| := abs_mh_ge k
      have hk : ν / 2 ≤ om ν k := by
        unfold om
        have : ν * (1 / 2) ≤ ν * |(k:ℝ) + 1 / 2| :=
          mul_le_mul_of_nonneg_left (by simpa [mh] using h1) hν.le
        linarith
      have hnn : 0 ≤ M * om ν k * ‖x.a k‖ ^ 2 := by have := hω k; positivity
      have h2 : 1 ≤ 2 / ν * om ν k := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hν]; linarith
      calc M * om ν k * ‖x.a k‖ ^ 2 ≤ (2 / ν * om ν k) * (M * om ν k * ‖x.a k‖ ^ 2) :=
            le_mul_of_one_le_left hnn h2
        _ = (2 / ν) * (M * om ν k ^ 2 * ‖x.a k‖ ^ 2) := by ring
    have sI : Summable fun k => M * om ν k * ‖x.a k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k => by have := hω k; positivity) hIk (x.summable.mul_left _)
    have hJk : ∀ k, |M * om ν k * mh k * ‖x.a k‖ ^ 2| =
        (1 / ν) * (M * om ν k ^ 2 * ‖x.a k‖ ^ 2) := by
      intro k
      have := ν_om_mh (ν := ν) k
      have hnn : 0 ≤ M * om ν k ^ 2 * ‖x.a k‖ ^ 2 := term_nonneg hM.le k _
      rw [show M * om ν k * mh k * ‖x.a k‖ ^ 2 =
        (1 / ν) * (M * (ν * om ν k * mh k) * ‖x.a k‖ ^ 2) by field_simp, this]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
      · rw [show M * -om ν k ^ 2 * ‖x.a k‖ ^ 2 = -(M * om ν k ^ 2 * ‖x.a k‖ ^ 2) by ring,
          mul_neg, abs_neg, abs_of_nonneg (by positivity)]
    have sJ : Summable fun k => |M * om ν k * mh k * ‖x.a k‖ ^ 2| := by
      simp_rw [hJk]; exact x.summable.mul_left _
    constructor
    · have hsumI : action x ≤ (2 / ν) * energy x := by
        unfold action energy
        rw [← tsum_mul_left]
        exact Summable.tsum_le_tsum hIk sI (x.summable.mul_left _)
      rw [← hIx, ← hEx]
      calc ν * action x / 2 ≤ ν * ((2 / ν) * energy x) / 2 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hsumI hν.le
        _ = energy x := by field_simp
    · rw [← hJx, ← hEx]
      have h1 : |reading x| ≤ ∑' k, |M * om ν k * mh k * ‖x.a k‖ ^ 2| := by
        have := norm_tsum_le_tsum_norm (f := fun k => M * om ν k * mh k * ‖x.a k‖ ^ 2)
          (by simpa using sJ)
        simpa [reading] using this
      simp_rw [hJk] at h1
      rw [tsum_mul_left] at h1
      have h2 : ν * |reading x| ≤ ν * ((1 / ν) * ∑' k, M * om ν k ^ 2 * ‖x.a k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hν.le
      rw [show ν * ((1 / ν) * ∑' k, M * om ν k ^ 2 * ‖x.a k‖ ^ 2) =
        ∑' k, M * om ν k ^ 2 * ‖x.a k‖ ^ 2 by field_simp] at h2
      exact h2
  · rintro ⟨h1, h2⟩
    have he : 0 < e := by have := mul_pos hν hI; linarith
    have hρ1 : 1 / 2 ≤ e / (ν * I) := by rw [le_div_iff₀ (by positivity)]; linarith
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, k₀ = ⌊e / (ν * I) - 1 / 2⌋ := ⟨_, rfl⟩
    have hk0 : 0 ≤ k₀ := hk₀ ▸ Int.floor_nonneg.2 (by linarith)
    have hh₁ : (k₀:ℝ) + 1 / 2 ≤ e / (ν * I) := by
      have := Int.floor_le (e / (ν * I) - 1 / 2); rw [← hk₀] at this; linarith
    have hh₂ : e / (ν * I) < (k₀:ℝ) + 1 / 2 + 1 := by
      have := Int.lt_floor_add_one (e / (ν * I) - 1 / 2); rw [← hk₀] at this; linarith
    -- shares of action between the two bands and between the two directions
    obtain ⟨I₁, hI₁⟩ : ∃ I₁ : ℝ, I₁ = ((k₀:ℝ) + 1 / 2 + 1 - e / (ν * I)) * I := ⟨_, rfl⟩
    obtain ⟨I₂, hI₂⟩ : ∃ I₂ : ℝ, I₂ = (e / (ν * I) - ((k₀:ℝ) + 1 / 2)) * I := ⟨_, rfl⟩
    obtain ⟨fp, hfp⟩ : ∃ fp : ℝ, fp = (1 + ν * j / e) / 2 := ⟨_, rfl⟩
    obtain ⟨fm, hfm⟩ : ∃ fm : ℝ, fm = (1 - ν * j / e) / 2 := ⟨_, rfl⟩
    have hj1 : -1 ≤ ν * j / e := by
      rw [le_div_iff₀ he]; have := neg_abs_le j; nlinarith [abs_nonneg j]
    have hj2 : ν * j / e ≤ 1 := by
      rw [div_le_iff₀ he]; have := le_abs_self j; nlinarith [abs_nonneg j]
    have hfp0 : 0 ≤ fp := by rw [hfp]; linarith
    have hfm0 : 0 ≤ fm := by rw [hfm]; linarith
    have hI₁0 : 0 ≤ I₁ := by rw [hI₁]; exact mul_nonneg (by linarith) hI.le
    have hI₂0 : 0 ≤ I₂ := by rw [hI₂]; exact mul_nonneg (by linarith) hI.le
    -- the four occupied indices: `k₀, k₀+1` and their reflections
    have d1 : k₀ + 1 ≠ k₀ := by omega
    have d2 : refl k₀ ≠ k₀ := by unfold refl; omega
    have d3 : refl k₀ ≠ k₀ + 1 := by unfold refl; omega
    have d4 : refl (k₀ + 1) ≠ k₀ := by unfold refl; omega
    have d5 : refl (k₀ + 1) ≠ k₀ + 1 := by unfold refl; omega
    have d6 : refl (k₀ + 1) ≠ refl k₀ := by unfold refl; omega
    obtain ⟨ia, hia⟩ : ∃ ia : ℤ → ℝ, ia = fun k =>
        if k = k₀ then I₁ * fp else if k = k₀ + 1 then I₂ * fp else
        if k = refl k₀ then I₁ * fm else if k = refl (k₀ + 1) then I₂ * fm else 0 := ⟨_, rfl⟩
    have e1 : ia k₀ = I₁ * fp := by rw [hia]; simp
    have e2 : ia (k₀ + 1) = I₂ * fp := by rw [hia]; simp [d1]
    have e3 : ia (refl k₀) = I₁ * fm := by rw [hia]; simp [d2, d3]
    have e4 : ia (refl (k₀ + 1)) = I₂ * fm := by rw [hia]; simp [d4, d5, d6]
    have hia0 : ∀ k, 0 ≤ ia k := fun k => by
      rw [hia]; simp only; split_ifs <;> positivity
    set F : Finset ℤ := {k₀, k₀ + 1, refl k₀, refl (k₀ + 1)} with hF
    have hsupp : ∀ k ∉ F, ia k = 0 := by
      intro k hk
      simp only [hF, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hia]
      simp only [ite_eq_right hk.1, ite_eq_right hk.2.1, ite_eq_right hk.2.2.1,
        ite_eq_right hk.2.2.2]
    let a : ℤ → ℂ := fun k => ((Real.sqrt (ia k / (M * om ν k)) : ℝ) : ℂ)
    have hnorm : ∀ k, M * om ν k * ‖a k‖ ^ 2 = ia k := by
      intro k
      simp only [a]
      have hMk : 0 < M * om ν k := mul_pos hM (hω k)
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (div_nonneg (hia0 k) hMk.le)]
      exact mul_div_cancel₀ _ hMk.ne'
    have hsuppE : ∀ k ∉ F, M * om ν k ^ 2 * ‖a k‖ ^ 2 = 0 := by
      intro k hk
      rw [show M * om ν k ^ 2 * ‖a k‖ ^ 2 = om ν k * (M * om ν k * ‖a k‖ ^ 2) by ring, hnorm,
        hsupp k hk, mul_zero]
    let x : FEModes ν M := ⟨a, summable_of_ne_finset_zero hsuppE⟩
    -- the sums over the four indices
    have sumF : ∀ g : ℤ → ℝ, ∑ k ∈ F, g k = g k₀ + g (k₀ + 1) + g (refl k₀) + g (refl (k₀ + 1)) := by
      intro g
      rw [hF, Finset.sum_insert (by simp [d1.symm, d2.symm, d4.symm]),
        Finset.sum_insert (by simp [d3.symm, d5.symm]),
        Finset.sum_insert (by simp [d6.symm]), Finset.sum_singleton]
      ring
    have o0 : om ν k₀ = ν * ((k₀:ℝ) + 1 / 2) := om_of_nonneg ν hk0
    have o1 : om ν (k₀ + 1) = ν * ((k₀:ℝ) + 1 / 2 + 1) := by
      rw [om_of_nonneg ν (by omega)]; push_cast; ring
    have m0 : mh k₀ = (k₀:ℝ) + 1 / 2 := rfl
    have m1 : mh (k₀ + 1) = (k₀:ℝ) + 1 / 2 + 1 := by unfold mh; push_cast; ring
    have hsumI : I₁ + I₂ = I := by rw [hI₁, hI₂]; ring
    have hsumf : fp + fm = 1 := by rw [hfp, hfm]; ring
    have hdiff : fp - fm = ν * j / e := by rw [hfp, hfm]; ring
    have hcent : ((k₀:ℝ) + 1 / 2) * I₁ + ((k₀:ℝ) + 1 / 2 + 1) * I₂ = e / ν := by
      rw [hI₁, hI₂]; field_simp; ring
    refine ⟨x, ?_, ?_, ?_⟩
    · show ∑' k, M * om ν k * ‖a k‖ ^ 2 = I
      simp_rw [hnorm]
      rw [tsum_eq_sum (fun k hk => hsupp k hk), sumF, e1, e2, e3, e4]
      linear_combination (I₁ + I₂) * hsumf + hsumI
    · show ∑' k, M * om ν k ^ 2 * ‖a k‖ ^ 2 = e
      have hE : ∀ k, M * om ν k ^ 2 * ‖a k‖ ^ 2 = om ν k * ia k := fun k => by
        rw [← hnorm]; ring
      simp_rw [hE]
      rw [tsum_eq_sum (fun k hk => by rw [hsupp k hk, mul_zero]), sumF, e1, e2, e3, e4,
        om_refl, om_refl, o0, o1]
      have : ν * (((k₀:ℝ) + 1 / 2) * I₁ + ((k₀:ℝ) + 1 / 2 + 1) * I₂) = e := by
        rw [hcent]; field_simp
      linear_combination this + ν * (((k₀:ℝ) + 1 / 2) * I₁ + ((k₀:ℝ) + 1 / 2 + 1) * I₂) * hsumf
    · show ∑' k, M * om ν k * mh k * ‖a k‖ ^ 2 = j
      have hJ : ∀ k, M * om ν k * mh k * ‖a k‖ ^ 2 = mh k * ia k := fun k => by
        rw [← hnorm]; ring
      simp_rw [hJ]
      rw [tsum_eq_sum (fun k hk => by rw [hsupp k hk, mul_zero]), sumF, e1, e2, e3, e4,
        mh_refl, mh_refl, m0, m1]
      have : (fp - fm) * (((k₀:ℝ) + 1 / 2) * I₁ + ((k₀:ℝ) + 1 / 2 + 1) * I₂) = j := by
        rw [hdiff, hcent]; field_simp
      linear_combination this

/-! ## The chart forms, their integral and the leaf reading (C428-443) -/

/-- C433-438: the two chart forms `α_N = I sin²(ϑ/2) dφ`, `α_S = −I cos²(ϑ/2) dφ` (their
`dφ`-components) differ by `I dφ`, and `∂_ϑ α_N = (I/2) sin ϑ`. -/
theorem chart_forms (I ϑ : ℝ) :
    I * Real.sin (ϑ / 2) ^ 2 - (-(I * Real.cos (ϑ / 2) ^ 2)) = I ∧
      HasDerivAt (fun t => I * Real.sin (t / 2) ^ 2) (I / 2 * Real.sin ϑ) ϑ := by
  constructor
  · have := Real.sin_sq_add_cos_sq (ϑ / 2); linear_combination I * this
  · have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) ϑ := by
      simpa using (hasDerivAt_id ϑ).div_const 2
    have h := ((h1.sin).mul (h1.sin)).const_mul I
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · show I * Real.sin (t / 2) ^ 2 = I * (Real.sin (t / 2) * Real.sin (t / 2))
      ring
    · rw [show Real.sin ϑ = Real.sin (2 * (ϑ / 2)) by ring_nf, Real.sin_two_mul]
      ring

/-- `C.LIFT`, C441; D2 `chart_period`: `∫₀^{2π} ∫₀^π (I/2) sin ϑ dϑ dφ = 2π I` for every `I`. -/
theorem chart_period (I : ℝ) :
    (∫ _ in (0:ℝ)..2 * π, ∫ θ in (0:ℝ)..π, I / 2 * Real.sin θ) = 2 * π * I := by
  simp only [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- C430-431: on one band `h > 0` of action `I`, `(b_h, b_{−h}) = √I e^{−iχ}(cos(ϑ/2),
e^{−iφ} sin(ϑ/2))` has `|b_h|² + |b_{−h}|² = I` and reading `J = h|b_h|² − h|b_{−h}|² = hI cos ϑ`;
on that leaf `J` takes every value in `[−hI, hI]`. -/
theorem leaf_reading (h I χ φ ϑ : ℝ) (hI : 0 ≤ I) :
    ‖(Real.sqrt I : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) * (Real.cos (ϑ / 2) : ℂ)‖ ^ 2 +
      ‖(Real.sqrt I : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) *
        (Complex.exp (-(φ : ℂ) * Complex.I) * (Real.sin (ϑ / 2) : ℂ))‖ ^ 2 = I ∧
    h * ‖(Real.sqrt I : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) * (Real.cos (ϑ / 2) : ℂ)‖ ^ 2 -
      h * ‖(Real.sqrt I : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) *
        (Complex.exp (-(φ : ℂ) * Complex.I) * (Real.sin (ϑ / 2) : ℂ))‖ ^ 2 = h * I * Real.cos ϑ := by
  have n1 : ‖Complex.exp (-(χ : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(χ : ℂ) * Complex.I = ((-χ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have n2 : ‖Complex.exp (-(φ : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  simp only [norm_mul, n1, n2, Complex.norm_real, Real.norm_eq_abs, mul_one, one_mul, mul_pow,
    sq_abs, Real.sq_sqrt hI]
  constructor
  · have := Real.sin_sq_add_cos_sq (ϑ / 2); linear_combination I * this
  · rw [show Real.cos ϑ = Real.cos (2 * (ϑ / 2)) by ring_nf, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (ϑ / 2)
    linear_combination (-(h * I)) * this

theorem leaf_reading_range {h I : ℝ} (hh : 0 < h) (hI : 0 < I) (j : ℝ) (hj : |j| ≤ h * I) :
    ∃ ϑ ∈ Icc 0 π, h * I * Real.cos ϑ = j := by
  have hj' : -1 ≤ j / (h * I) ∧ j / (h * I) ≤ 1 := by
    have hhI : 0 < h * I := mul_pos hh hI
    constructor
    · rw [le_div_iff₀ hhI]; linarith [neg_abs_le j]
    · rw [div_le_iff₀ hhI]; linarith [le_abs_self j]
  refine ⟨Real.arccos (j / (h * I)), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  rw [Real.cos_arccos hj'.1 hj'.2]
  field_simp

/-- C443: the phase `exp(2πi I/s)` of a full `φ` turn returns exactly when `I/s ∈ ℤ`; this holds
for the chart integral at every `I > 0` before any physical comparison selects `s`. -/
theorem chart_return_iff (I s : ℝ) (hs : 0 < s) :
    Complex.exp (((2 * π * I / s : ℝ) : ℂ) * Complex.I) = 1 ↔ ∃ n : ℤ, I = n * s := by
  rw [exp_mul_I_eq_one_iff, Real.cos_eq_one_iff]
  have hpi : 0 < 2 * π := by positivity
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    field_simp at hn
    linarith
  · rintro ⟨n, rfl⟩
    exact ⟨n, by field_simp⟩

/-- C443: scaling `(w, p) ↦ λ(w, p)` multiplies energy, action and reading by `λ²`, so the free
Form has no least positive action. -/
theorem no_least_action (x : FEModes ν M) (hx : 0 < action x) :
    ∃ y : FEModes ν M, 0 < action y ∧ action y < action x := by
  let y : FEModes ν M := ⟨fun k => (1 / 2 : ℂ) * x.a k, by
    have : (fun k => M * om ν k ^ 2 * ‖(1 / 2 : ℂ) * x.a k‖ ^ 2) =
        fun k => (1 / 4) * (M * om ν k ^ 2 * ‖x.a k‖ ^ 2) := by
      funext k; rw [norm_mul]; norm_num; ring
    rw [this]; exact x.summable.mul_left _⟩
  have hy : action y = (1 / 4) * action x := by
    unfold action
    rw [← tsum_mul_left]
    congr 1; funext k
    show M * om ν k * ‖(1 / 2 : ℂ) * x.a k‖ ^ 2 = 1 / 4 * (M * om ν k * ‖x.a k‖ ^ 2)
    rw [norm_mul]; norm_num; ring
  exact ⟨y, by rw [hy]; positivity, by rw [hy]; linarith⟩

/-! ## The registered overlap (C405) and the power of opposite drives (C352-355) -/

/-- `C.LIFT`, C405: on two registered copies `A = (√3/2, 1/2)` and `B_φ = (1/2, e^{iφ}√3/2)` the
normalised overlap is `√3(1 + e^{iφ})/4`, with squared magnitude `3(1 + cos φ)/8`: `3/4` at
`φ = 0`, `3/8` at `φ = π/2`. -/
theorem registered_overlap (φ : ℝ) :
    ((√3 / 2 : ℝ) : ℂ) * (1 / 2) + ((1 / 2 : ℝ) : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) *
      ((√3 / 2 : ℝ) : ℂ)) = ((√3 : ℝ) : ℂ) * (1 + Complex.exp ((φ : ℂ) * Complex.I)) / 4 ∧
    Complex.normSq (((√3 : ℝ) : ℂ) * (1 + Complex.exp ((φ : ℂ) * Complex.I)) / 4) =
      3 * (1 + Real.cos φ) / 8 := by
  constructor
  · push_cast; ring
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show ((√3 : ℝ) : ℂ) * (1 + ((Real.cos φ : ℝ) + (Real.sin φ : ℝ) * Complex.I)) / 4 =
        ((√3 * (1 + Real.cos φ) / 4 : ℝ) : ℂ) + ((√3 * Real.sin φ / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.normSq_add_mul_I]
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hp := Real.sin_sq_add_cos_sq φ
    linear_combination ((1 + Real.cos φ) ^ 2 + Real.sin φ ^ 2) / 16 * h3 + 3 / 16 * hp

/-- `C.VAR`, C352-355: for the power functional `Ė[f] = (1/2π)∫ f p dθ` of C350 and the
reading `J = −M (1/2π)∫ p w_θ dθ`, the two drives `f_± = ±F₀ w_θ` differ in power by
`−2F₀J/M`. -/
theorem opposite_drives_power (M F₀ : ℝ) (hM : M ≠ 0) (p wθ : ℝ → ℝ) :
    1 / (2 * π) * (∫ θ in (0:ℝ)..(2 * π), (F₀ * wθ θ) * p θ) -
      1 / (2 * π) * (∫ θ in (0:ℝ)..(2 * π), (-F₀ * wθ θ) * p θ) =
      -2 * F₀ * (-M * (1 / (2 * π) * ∫ θ in (0:ℝ)..(2 * π), p θ * wθ θ)) / M := by
  have e1 : ∫ θ in (0:ℝ)..(2 * π), (F₀ * wθ θ) * p θ =
      F₀ * ∫ θ in (0:ℝ)..(2 * π), p θ * wθ θ := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; ring
  have e2 : ∫ θ in (0:ℝ)..(2 * π), (-F₀ * wθ θ) * p θ =
      -F₀ * ∫ θ in (0:ℝ)..(2 * π), p θ * wθ θ := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; ring
  rw [e1, e2]
  field_simp
  ring

end Patterns.Analysis.Colour

/-! ## Axiom audit -/

#print axioms Patterns.Analysis.Colour.twisted_to_periodic
#print axioms Patterns.Analysis.Colour.harmonic_twisted_iff
#print axioms Patterns.Analysis.Colour.harmonic_frequency
#print axioms Patterns.Analysis.Colour.twisted_reconstruction
#print axioms Patterns.Analysis.Colour.directional_sums
#print axioms Patterns.Analysis.Colour.free_evolution_isometry
#print axioms Patterns.Analysis.Colour.direction_vector
#print axioms Patterns.Analysis.Colour.colour_fibre
#print axioms Patterns.Analysis.Colour.colour_fixed_action
#print axioms Patterns.Analysis.Colour.chart_forms
#print axioms Patterns.Analysis.Colour.chart_period
#print axioms Patterns.Analysis.Colour.leaf_reading
#print axioms Patterns.Analysis.Colour.leaf_reading_range
#print axioms Patterns.Analysis.Colour.chart_return_iff
#print axioms Patterns.Analysis.Colour.no_least_action
#print axioms Patterns.Analysis.Colour.registered_overlap
#print axioms Patterns.Analysis.Colour.opposite_drives_power
