import InternalWaveSpeed.Dispersion
import Patterns.Finite.Algebra
import Patterns.Analysis.Spin
import CollapseFromObservation.TripsColour

/-!
# Least energy on a specified complete-wave comparison
HINT, msg_860, 30 November 2026: "My intuition is that the wave is vibrating at a speed of C, but this is just a guess."
The action count, mode index, spin projection and signed circulation have different owners.
-/

namespace InternalWaveSpeed

open Real
open Patterns.Analysis

/-- B. Positive modal actions, at any summable spectrum. The two series implement the
same-space canonical coordinates of I-fl-N1, I-in-N, I-gc-N, I-ec-N or I-col-N.
Their use for a physical wave is conditional on that space's Form (UNTRACED).
No whole-unit comparison is needed for this mathematical inequality or its equality case. -/
theorem modal_minimum {ι : Type*} {A ω : ι → ℝ} {w Q E : ℝ}
    (hA : ∀ i, 0 ≤ A i) (hLow : ∀ i, w ≤ ω i)
    (hAction : HasSum A Q) (hEnergy : HasSum (fun i => ω i * A i) E) :
    w * Q ≤ E ∧ (E = w * Q ↔ ∀ i, A i = 0 ∨ ω i = w) := by
  have hBase := hAction.mul_left w
  have hLe : ∀ i, w * A i ≤ ω i * A i :=
    fun i => mul_le_mul_of_nonneg_right (hLow i) (hA i)
  have hDiff := hEnergy.sub hBase
  constructor
  · exact hasSum_le hLe hBase hEnergy
  · constructor
    · intro he i
      have hI := hDiff.summable.le_tsum i (fun j _ => sub_nonneg.mpr (hLe j))
      rw [hDiff.tsum_eq, he, sub_self] at hI
      change ω i * A i - w * A i ≤ 0 at hI
      have hz : (ω i - w) * A i = 0 := by
        rw [sub_mul]
        exact le_antisymm hI (sub_nonneg.mpr (hLe i))
      rcases mul_eq_zero.mp hz with h | h
      · exact Or.inr (sub_eq_zero.mp h)
      · exact Or.inl h
    · intro h
      apply hEnergy.unique
      apply hBase.congr_fun
      intro i
      rcases h i with hi | hi <;> simp [hi]

/-- B. On the candidate common-phase closing Q = |m|s, the energy floor is attained
exactly on the lowest-frequency eigenspace. CLOSING-F/I/G/E/C: UNTRACED where unselected.
TRIP-1 certifies each specified returning turn conditional on its trip premises. -/
theorem whole_action_minimum {ι : Type*} {A ω : ι → ℝ} {w Q E s : ℝ} (m : ℤ)
    (hA : ∀ i, 0 ≤ A i) (hLow : ∀ i, w ≤ ω i)
    (hAction : HasSum A Q) (hEnergy : HasSum (fun i => ω i * A i) E)
    (hClosing : Q = |(m : ℝ)| * s) :
    |(m : ℝ)| * s * w ≤ E ∧ (E = |(m : ℝ)| * s * w ↔ ∀ i, A i = 0 ∨ ω i = w) := by
  simpa only [hClosing, mul_comm w] using modal_minimum hA hLow hAction hEnergy

/-- A lowest mode of frequency w carries the prescribed positive action by an explicit
turning amplitude. FORM: the real oscillator E = Iω²A²/2 and action E/ω (UNTRACED as
physical selections). This gives attainment for every available common-phase lowest mode. -/
theorem ground_amplitude {I w Q : ℝ} (hI : 0 < I) (hw : 0 < w) (hQ : 0 ≤ Q) :
    ∃ A : ℝ, I * w ^ 2 * A ^ 2 / 2 = Q * w := by
  refine ⟨√(2 * Q / (I * w)), ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- A literal first-mode wave of half a trial action on an unrestricted real oscillator.
This proves that spatial return and the quadratic energy alone give no positive action
unit on F, I, G or EC. Their physical complete-packet comparisons are UNTRACED. -/
theorem subunit_ground {I w s : ℝ} (hI : 0 < I) (hw : 0 < w) (hs : 0 < s) :
    ∃ A : ℝ, 0 < I * w ^ 2 * A ^ 2 / 2 ∧ I * w ^ 2 * A ^ 2 / 2 < s * w := by
  obtain ⟨A, h⟩ := ground_amplitude hI hw (by positivity : 0 ≤ s / 2)
  refine ⟨A, ?_⟩
  rw [h]
  constructor
  · positivity
  · nlinarith [mul_pos hs hw]

/-- B, electric. CU-P11 (UNTRACED) acts on the signed value-plane circulation. For a
nonzero integer the equality case of the full summable electric wave is a first circular mode.
The three coefficients are positive on the electric Form. -/
theorem electric_whole {μ v L s : ℝ} (hμ : 0 < μ) (hv : 0 < v) (hL : 0 < L)
    (hs : 0 < s) (m : ℤ) (hm : m ≠ 0) (x : Electric.ModalState μ v L)
    (hCU : Electric.electricJ x = m * s) :
    |(m : ℝ)| * s * Electric.om v L 1 ≤ Electric.electricEnergy x ∧
    (Electric.electricEnergy x = |(m : ℝ)| * s * Electric.om v L 1 ↔ Electric.FirstCircular x) := by
  have hj : Electric.electricJ x ≠ 0 := by
    rw [hCU]
    exact mul_ne_zero (by exact_mod_cast hm) hs.ne'
  have h := (Electric.electric_energy_bound hμ hv hL x).2.2
  have he := Electric.electric_equality_case hμ hv hL x hj
  simpa only [hCU, abs_mul, abs_of_pos hs, mul_comm (Electric.om v L 1)] using And.intro h he

/-- Every value above the electric floor, including the floor, has a first-mode ellipse
of that signed circulation. DERIVED on the electric Form. Applying it to a complete whole
uses CU-P11 (UNTRACED). -/
theorem electric_realization {μ w J E : ℝ} (hμ : 0 < μ) (hw : 0 < w)
    (hE : |J| * w ≤ E) :
    ∃ A B : ℝ, Patterns.Finite.Algebra.modeJ μ w A B = J ∧
      Patterns.Finite.Algebra.modeE μ w A B = E := by
  obtain ⟨A, B, hj, he⟩ :=
    (Patterns.Finite.Algebra.single_mode_realizable μ w J (E / w) hμ hw).2
      ((le_div_iff₀ hw).2 hE)
  exact ⟨A, B, hj, (div_left_inj' hw.ne').mp he⟩

/-- The fundamental of the signed colour seam is ν/2. DERIVED on CC-P01/02 (UNTRACED). -/
theorem colour_lowest (k : ℤ) : (1 / 2 : ℝ) ≤ (Mode.colour k).factor := by
  change 1 / 2 ≤ |(k : ℝ) + 1 / 2|
  by_cases h : 0 ≤ k
  · have hk : (0 : ℝ) ≤ k := by exact_mod_cast h
    exact (by linarith : (1/2 : ℝ) ≤ (k : ℝ) + 1/2).trans (le_abs_self _)
  · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    exact (by linarith : (1/2 : ℝ) ≤ -((k : ℝ) + 1/2)).trans (neg_le_abs _)

/-- Signed translation on a periodic or twisted circle. DERIVED from the nonnegative
directional energies of the Form. At fixed translation J, *any* one-direction spectrum
attains equality. Choosing J, 2J, or a sign-return lattice as the closing is UNTRACED. -/
theorem translation_minimum {plus minus rate J E : ℝ} (hp : 0 ≤ plus) (hn : 0 ≤ minus)
    (hr : 0 < rate) (hE : E = plus + minus) (hJ : rate * J = plus - minus) :
    |J| * rate ≤ E ∧ (E = |J| * rate ↔ plus = 0 ∨ minus = 0) := by
  have ha : |J| * rate = |plus - minus| := by
    rw [← hJ, abs_mul, abs_of_pos hr, mul_comm]
  rw [ha, hE]
  rcases le_total minus plus with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · linarith
    · constructor
      · exact fun he => Or.inr (by linarith)
      · rintro (he | he) <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · linarith
    · constructor
      · exact fun he => Or.inl (by linarith)
      · rintro (he | he) <;> linarith

/-- The time return closes on E/w itself. With its own unit this gives equality on all
spectra. This choice of a physical turn is UNTRACED (TRIP-1, circle_closings,
colour_closings). w is ν/2 on the twisted circle. -/
theorem time_return_energy {E w s : ℝ} (hw : 0 < w) (m : ℕ)
    (hTime : E / w = m * s) : E = m * s * w := (div_eq_iff hw.ne').mp hTime

/-- B, spin. On the complete positive-frequency eigenchannel, C-LIFT/C-DOMAIN
(UNTRACED, on their stated family) give the action count. E = ωQ belongs to the spin
Form. This is the action count n, independent of the magnetic projection. -/
theorem spin_whole {Q s Ω E : ℝ} (l : ℕ) (hs : 0 < s) (hQ : 0 < Q)
    (hClosing : Complex.exp (((2 * π * Q / s : ℝ) : ℂ) * Complex.I) = 1)
    (hE : E = (Ω * (Mode.spin l).factor) * Q) :
    ∃ n : ℕ, 0 < n ∧ Q = n * s ∧ E = n * s * (Mode.spin l).factor * Ω := by
  obtain ⟨n, hn, h⟩ := (Spin.complete_action_return Q s hs hQ).1 hClosing
  exact ⟨n, hn, h, by rw [hE, h]; ring⟩

/-- The first non-scalar spin degree has factor √3. Equality holds precisely at degree
one. DERIVED on the round spin Form (UNTRACED). -/
theorem spin_lowest (l : ℕ) (hl : 1 ≤ l) :
    √3 ≤ (Mode.spin l).factor ∧ ((Mode.spin l).factor = √3 ↔ l = 1) := by
  have h : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hp : (3 : ℝ) ≤ (l : ℝ) * (l + 2) := by nlinarith
  constructor
  · exact Real.sqrt_le_sqrt hp
  · change √((l : ℝ) * (l + 2)) = √3 ↔ l = 1
    rw [Real.sqrt_inj (by positivity) (by norm_num)]
    constructor
    · intro he
      have : (l : ℝ) = 1 := by nlinarith
      exact_mod_cast this
    · rintro rfl
      norm_num

/-- B,C,E. At positive size and energy the energy floor and the size constraint are
equivalent, including equality. Numerator K is |m|s times the *space's* factor times C.
SPEED-C is HINT when used in forming K. -/
theorem size_floor {r E K : ℝ} (hr : 0 < r) (hE : 0 < E) :
    (K / r ≤ E ↔ K / E ≤ r) ∧ (E = K / r ↔ r = K / E) := by
  constructor
  · rw [div_le_iff₀ hr, div_le_iff₀ hE, mul_comm]
  · rw [eq_div_iff hr.ne', eq_div_iff hE.ne', mul_comm]

end InternalWaveSpeed
