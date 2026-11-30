import CollapseFromObservation.DomainReadings
import Quarks.Up.Flavour
import Quarks.Up.Electric
import Quarks.Up.Colour

/-!
# The flavour repeat, proton thirds and colour sign

HINT, msg_865, 30 November 2026: "we need a standing wave in all internal dimensions, and it can't interfere with itself in the past and future."
HINT, msg_112, 16 November 2026. The author quoted the session's sentence as "an important point":
"This is an important point... Only afterwards do we look at it and ask whether it looks like three
smaller patterns inside". His own words follow: "I don't think it has the three patterns, just what
is observed. That said, you might see the patterns if you take the fourier transform (or the
equivalent for the internal space).  The stability comes from the small amount of admissable
possibilities that are passed from granularity to collapse."
The preparation is the whole proton of III-up §III-09. The choices of repeat in these calculations
are the flavour clock period, the electric oriented turn, and, for the sign example, one colour
circuit. DOMAIN.md lists the physical identifications for each.
-/

open Finset Real

namespace CollapseFromObservation.Domain

open Trips

/-- Flavour coordinate of D-SPACE on the cycle of length 2π/ω₁. -/
def FlavourTime (s E ω₁ : ℝ) : Prop :=
  DSpace (singleReturn 2 (turnFactor ((E / ω₁) / s)))

/-- A comparison test on each mode's own orbit, used to compare the two domains. -/
def ModeByMode (s : ℝ) (S : Finset ℕ) (J : ℕ → ℝ) : Prop := ∀ n ∈ S, WholeTurn s (J n)

theorem flavour_time_iff {s : ℝ} (hs : 0 < s) (E ω₁ : ℝ) :
    FlavourTime s E ω₁ ↔ ∃ m : ℤ, E / ω₁ = m * s :=
  (dSpace_single_iff _ _).trans (dJoint_iff_lattice hs)

open Quarks.Up.Flavour

/-- Both time translates of the actual QS-05 wave return to the initial wave. -/
theorem flavour_repeats (S : Finset ℕ) (A δ : ℕ → ℝ) {v L : ℝ} (hv : 0 < v)
    (hL : 0 < L) (τ ξ : ℝ) :
    wave S A δ v L (τ + 2 * π / modeFreq v L 1) ξ = wave S A δ v L τ ξ ∧
    wave S A δ v L (τ - 2 * π / modeFreq v L 1) ξ = wave S A δ v L τ ξ := by
  refine ⟨Lemma.wave_return S A δ v L τ ξ hv.ne' hL.ne', ?_⟩
  simpa using (Lemma.wave_return S A δ v L (τ - 2 * π / modeFreq v L 1) ξ hv.ne' hL.ne').symm

/-- The integral energy of the whole finite fixed-end wave gives one weighted lattice test. -/
theorem flavour_wave_lattice {s v L : ℝ} (hs : 0 < s) (hv : 0 < v) (hL : 0 < L)
    (I : ℝ) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (A δ : ℕ → ℝ) (τ : ℝ) :
    FlavourTime s (waveEnergy I v L S A δ τ) (modeFreq v L 1) ↔
      ∃ m : ℤ, ∑ n ∈ S, (n : ℝ) * modeAction I (modeFreq v L n) (A n) = m * s := by
  rw [flavour_time_iff hs, Lemma.wave_energy_modal I v L hL S hS, Lemma.candidate_cycles]
  simp [mul_div_cancel_left₀, (Lemma.modeFreq_pos v L hv hL 1 one_pos).ne']

/-- Every integer-weighted sum of modal lattice actions is a lattice action in this space. -/
theorem modes_imply_weighted_turn {s : ℝ} (hs : 0 < s) {S : Finset ℕ} {J : ℕ → ℝ}
    (h : ModeByMode s S J) (w : ℕ → ℕ) : WholeTurn s (∑ n ∈ S, (w n : ℝ) * J n) := by
  classical
  have witnesses : ∀ n, ∃ m : ℤ, n ∈ S → J n = m * s := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨m, hm⟩ := (wholeTurn_iff hs.ne').mp (h n hn)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun hm => (hn hm).elim⟩
  choose z hz using witnesses
  apply (wholeTurn_iff hs.ne').mpr
  refine ⟨∑ n ∈ S, (w n : ℤ) * z n, ?_⟩
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun n hn => by rw [hz n hn]; ring

/-- Complete classification. A mode-by-mode pass with a failing time repeat has empty support. -/
theorem flavour_domain_difference {s : ℝ} (hs : 0 < s) (S : Finset ℕ) (J : ℕ → ℝ) :
    ((WholeTurn s (∑ n ∈ S, (n : ℝ) * J n) ∧ ¬ ModeByMode s S J) ↔
      (∃ m : ℤ, ∑ n ∈ S, (n : ℝ) * J n = m * s) ∧
      ∃ n ∈ S, ¬ ∃ z : ℤ, J n = z * s) ∧
    ¬ (ModeByMode s S J ∧ ¬ WholeTurn s (∑ n ∈ S, (n : ℝ) * J n)) := by
  constructor
  · simp [ModeByMode, wholeTurn_iff hs.ne']
  · rintro ⟨hall, hfail⟩
    exact hfail (modes_imply_weighted_turn hs hall id)

/-- The two certified QS-05 shares and the complete lattice of Q_F for the actual up wave. -/
theorem up_flavour_time {s I v L Q : ℝ} (hs : 0 < s) (hI : 0 < I) (hv : 0 < v)
    (hL : 0 < L) (hQ : 0 ≤ Q) (δ : ℕ → ℝ) (τ : ℝ) :
    modeAction I (modeFreq v L 1) (exampleAmp I v L Q 1) = 2 / 3 * Q ∧
    modeAction I (modeFreq v L 2) (exampleAmp I v L Q 2) = 1 / 3 * Q ∧
    (FlavourTime s (waveEnergy I v L {1, 2} (exampleAmp I v L Q) δ τ) (modeFreq v L 1) ↔
      ∃ m : ℤ, Q = (3 / 4) * m * s) := by
  obtain ⟨_, h₁, h₂, _⟩ := Lemma.example_modes I v L Q hI hv hL hQ
  refine ⟨h₁, h₂, ?_⟩
  rw [flavour_time_iff hs, (Lemma.example_wave I v L Q hI hv hL hQ δ τ).1,
    show 4 / 3 * modeFreq v L 1 * Q / modeFreq v L 1 = 4 / 3 * Q by
      field_simp [(Lemma.modeFreq_pos v L hv hL 1 one_pos).ne']]
  exact exists_congr fun z => ⟨fun h => by linarith, fun h => by linarith⟩

theorem up_modal_lattice {s : ℝ} (hs : 0 < s) (Q : ℝ) :
    (WholeTurn s (2 / 3 * Q) ∧ WholeTurn s (1 / 3 * Q)) ↔ ∃ z : ℤ, Q = 3 * z * s := by
  simp only [wholeTurn_iff hs.ne']
  constructor
  · rintro ⟨_, z, hz⟩
    exact ⟨z, by linarith⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨2 * z, by push_cast; ring⟩, ⟨z, by ring⟩⟩

/-- On the allowed up lattice, the test on both individual actions passes every fourth step. -/
theorem up_modes_at_step {s : ℝ} (hs : 0 < s) (m : ℤ) :
    let Q := (3 / 4 : ℝ) * m * s
    (WholeTurn s (2 / 3 * Q) ∧ WholeTurn s (1 / 3 * Q)) ↔ 4 ∣ m := by
  dsimp only
  rw [up_modal_lattice hs]
  constructor
  · rintro ⟨z, hz⟩
    have he := mul_right_cancel₀ hs.ne' hz
    have : (m : ℝ) = 4 * z := by linarith
    exact ⟨z, by exact_mod_cast this⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by push_cast; ring⟩

/-- If each modal contribution is tested over the *shared* time repeat, both pass at even steps. -/
theorem up_shared_period_modes {s : ℝ} (hs : 0 < s) (m : ℤ) :
    let Q := (3 / 4 : ℝ) * m * s
    (WholeTurn s (2 / 3 * Q) ∧ WholeTurn s (2 * (1 / 3 * Q))) ↔ 2 ∣ m := by
  dsimp only
  have h₁ : (2 / 3) * ((3 / 4 : ℝ) * m * s) = ((m : ℝ) / 2) * s := by ring
  have h₂ : 2 * (1 / 3 * ((3 / 4 : ℝ) * m * s)) = ((m : ℝ) / 2) * s := by ring
  rw [h₁, h₂, and_self, wholeTurn_iff hs.ne']
  constructor
  · rintro ⟨z, hz⟩
    have he := mul_right_cancel₀ hs.ne' hz
    have : (m : ℝ) = 2 * z := by linarith
    exact ⟨z, by exact_mod_cast this⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by push_cast; ring⟩

/-- At the first positive up step neither modal action passes alone. Even when each mode is
followed for the whole clock period, both contributions are half a unit. -/
theorem up_first_step {s : ℝ} (hs : 0 < s) :
    let Q := (3 / 4) * s
    WholeTurn s ((2 / 3) * Q + 2 * ((1 / 3) * Q)) ∧
    ¬ WholeTurn s ((2 / 3) * Q) ∧ ¬ WholeTurn s ((1 / 3) * Q) ∧
    ¬ WholeTurn s (2 * ((1 / 3) * Q)) := by
  dsimp only
  have small {J : ℝ} (hJ : 0 < J) (hlt : J < s) : ¬ WholeTurn s J :=
    fun h => (not_lt_of_ge (wholeTurn_pos_ge hs hJ h)) hlt
  refine ⟨(wholeTurn_iff hs.ne').mpr ⟨1, by push_cast; ring⟩, ?_, ?_, ?_⟩ <;>
    apply small <;> linarith

open Quarks.Core.Types.Electric

/-- QS-03's actual circles, including the negative circulation, at every clock reading. -/
theorem proton_electric_dSpace (τ : ℝ) :
    let J₁ := modeJ 1 (circX 1 (2/3) 0 τ) (circV 1 (2/3) 0 τ)
    let J₂ := modeJ 1 (circX 2 (2/3) (π/2) τ) (circV 2 (2/3) (π/2) τ)
    let J₃ := modeJ 1 (circX 3 (-1/3) π τ) (circV 3 (-1/3) π τ)
    J₁ = 2/3 ∧ J₂ = 2/3 ∧ J₃ = -1/3 ∧ J₁ + J₂ + J₃ = 1 ∧
      DSpace (singleReturn 0 (turnFactor ((J₁ + J₂ + J₃) / 1))) := by
  obtain ⟨h₁, h₂, h₃, _, _, _, hJ, _⟩ := Quarks.Up.Electric.Closed.thirds_proton_closed τ
  refine ⟨h₁, h₂, h₃, hJ, (dSpace_single_iff _ _).mpr ?_⟩
  rw [hJ, div_one, turnFactor_eq_one_iff]
  exact ⟨1, by norm_num⟩

theorem proton_modal_thirds_fail :
    ¬ WholeTurn 1 (2/3) ∧ ¬ WholeTurn 1 (-1/3) := by
  rw [wholeTurn_iff one_ne_zero, wholeTurn_iff one_ne_zero]
  constructor <;> rintro ⟨z, hz⟩
  · have h : (3 : ℝ) * z = 2 := by linarith
    have : 3 * z = 2 := by exact_mod_cast h
    omega
  · have h : (3 : ℝ) * z = -1 := by linarith
    have : 3 * z = -1 := by exact_mod_cast h
    omega

/-- The QS-04 line sign, expressed in TRIP-1's phase convention. -/
theorem colour_line_sign (m : ℝ) : turnFactor m = -1 ↔ ∃ b : ℤ, m = b + 1/2 := by
  have he : turnFactor m = Complex.exp (2 * π * Complex.I * (m : ℂ)) := by
    unfold turnFactor
    congr 1
    push_cast
    ring
  rw [he]
  exact Quarks.Up.Colour.Closed.twisted_return_closed m

/-- Half a normalized electric turn, a colour line on one circuit, five unit returns. -/
noncomputable def electricColour (m : ℝ) : Fin 7 → ℂ :=
  ![turnFactor (1/2), turnFactor m, 1, 1, 1, 1, 1]

/-- With a negative electric return, precisely the half-integer colour lines restore joint closure. -/
theorem electric_colour_joint_only (m : ℝ) {whole : ℂ}
    (hp : ProductReturn (electricColour m) whole) :
    (DJoint whole ∧ ¬ DSpace (electricColour m)) ↔ ∃ b : ℤ, m = b + 1/2 := by
  have he : turnFactor (1/2) = -1 := (colour_line_sign _).mpr ⟨0, by norm_num⟩
  have he' : turnFactor (2 : ℝ)⁻¹ = -1 := by simpa only [one_div] using he
  have hw : whole = -turnFactor m := by
    rw [hp]
    simp [electricColour, Fin.prod_univ_succ, he']
  have hlocal : ¬ DSpace (electricColour m) := by
    intro h
    have h₀ := h 0
    norm_num [electricColour, he] at h₀
  rw [← colour_line_sign, DJoint, hw]
  simp [hlocal, neg_eq_iff_eq_neg]

/-- On PRODUCT-RETURN (UNTRACED), the hypothesis `hp`: the electric half turn and the colour line
`m = 1/2` both return `-1`, the joint return is `+1`, and D-SPACE fails. -/
theorem two_negative_returns {whole : ℂ} (hp : ProductReturn (electricColour (1/2)) whole) :
    electricColour (1/2) 0 = -1 ∧ electricColour (1/2) 1 = -1 ∧ DJoint whole ∧
      ¬ DSpace (electricColour (1/2)) := by
  have h : ∃ z : ℤ, (1/2 : ℝ) = z + 1/2 := ⟨0, by norm_num⟩
  have hsign := (colour_line_sign _).mpr h
  exact ⟨hsign, hsign, (electric_colour_joint_only _ hp).mpr h⟩

end CollapseFromObservation.Domain
