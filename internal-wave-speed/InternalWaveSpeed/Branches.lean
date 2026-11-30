import InternalWaveSpeed.WholeEnergy
import Pilot.P.Constants

/-!
# The unit, the cycle, and the ruler

HINT, 30 November 2026, msg_860: "My intuition is that the wave is vibrating at a speed of C, but this is just a guess."
Each result retains the action comparison of its own space.
-/

namespace InternalWaveSpeed

open Real
open Patterns.Analysis

/-- B. For an identified common-phase comparison on any ONE space, the sharp size floor
and its saturation follow from the modal sums. Use f = π, 1, √F, 1/2 or √3 as appropriate.
The source Form and the physical closing are UNTRACED. SPEED-C is HINT. -/
theorem complete_size {ι : Type*} {A ω : ι → ℝ} {v C r s Q E f : ℝ} (m : ℤ)
    (hr : 0 < r) (hE : 0 < E) (hSpeed : SpeedC v C)
    (hA : ∀ i, 0 ≤ A i) (hSpectrum : ∀ i, f * v / r ≤ ω i)
    (hAction : HasSum A Q) (hEnergy : HasSum (fun i => ω i * A i) E)
    (hClosing : Q = |(m : ℝ)| * s) :
    |(m : ℝ)| * s * f * C / E ≤ r ∧
    (r = |(m : ℝ)| * s * f * C / E ↔ ∀ i, A i = 0 ∨ ω i = f * C / r) := by
  change v = C at hSpeed
  subst v
  have h := whole_action_minimum m hA hSpectrum hAction hEnergy hClosing
  have hid : |(m : ℝ)| * s * (f * C / r) = |(m : ℝ)| * s * f * C / r := by ring
  rw [hid] at h
  have hs := size_floor (K := |(m : ℝ)| * s * f * C) hr hE
  exact ⟨hs.1.mp h.1, hs.2.symm.trans h.2⟩

/-- B. The exact electric sector bound under SPEED-C (HINT) and CU-P11 (UNTRACED),
on the full source ModalState. Saturation is a first circular mode. -/
theorem electric_size {μ v L C s : ℝ} (hμ : 0 < μ) (hv : 0 < v) (hL : 0 < L)
    (hs : 0 < s) (m : ℤ) (hm : m ≠ 0) (x : Electric.ModalState μ v L)
    (hSpeed : SpeedC v C) (hCU : Electric.electricJ x = m * s) :
    |(m : ℝ)| * π * s * C / Electric.electricEnergy x ≤ L ∧
    (L = |(m : ℝ)| * π * s * C / Electric.electricEnergy x ↔ Electric.FirstCircular x) := by
  change v = C at hSpeed
  subst C
  have h := electric_whole hμ hv hL hs m hm x hCU
  have hid : |(m : ℝ)| * s * Electric.om v L 1 = |(m : ℝ)| * π * s * v / L := by
    simp [Electric.om]
    ring
  rw [hid] at h
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hE : 0 < Electric.electricEnergy x :=
    lt_of_lt_of_le (by positivity : 0 < |(m : ℝ)| * π * s * v / L) h.1
  have hSize := size_floor (K := |(m : ℝ)| * π * s * v) hL hE
  exact ⟨hSize.1.mp h.1, hSize.2.symm.trans h.2⟩

/-- B. Real signed translation on the entire finite-energy colour carrier. CC-P01/02:
UNTRACED. TRIP-1's double circuit compares 2J = m s, and its single signed circuit
compares J = (m+1/2)s on TRIP-SIGN. The exact bound below applies to both substitutions.
hRate is SPEED-C on colour, ν_C = C/a_C (HINT, msg_860). -/
theorem colour_signed_size {ν a C M : ℝ} (hν : 0 < ν) (ha : 0 < a) (hM : 0 < M)
    (x : Colour.FEModes ν M) (hRate : ν = C / a) (hE : 0 < Colour.energy x) :
    |Colour.reading x| * C / Colour.energy x ≤ a ∧
    (a = |Colour.reading x| * C / Colour.energy x ↔
      Colour.energyPlus x = 0 ∨ Colour.energyMinus x = 0) := by
  have hp : 0 ≤ Colour.energyPlus x := tsum_nonneg fun k => by
    split_ifs <;> first | exact Colour.term_nonneg hM.le _ _ | exact le_rfl
  have hn : 0 ≤ Colour.energyMinus x := tsum_nonneg fun k => by
    split_ifs <;> first | exact Colour.term_nonneg hM.le _ _ | exact le_rfl
  obtain ⟨he, hj⟩ := Colour.directional_sums hM.le x
  have h := translation_minimum hp hn hν he hj
  have hid : |Colour.reading x| * ν = |Colour.reading x| * C / a := by
    calc
      _ = |Colour.reading x| * (C / a) := congrArg (fun t => |Colour.reading x| * t) hRate
      _ = _ := by ring
  rw [hid] at h
  have hSize := size_floor (K := |Colour.reading x| * C) ha hE
  exact ⟨hSize.1.mp h.1, hSize.2.symm.trans h.2⟩

/-- B. The selected spatial spectra themselves provide the least-frequency coefficients
used by complete_size. On the scalar spin degree the bounded constant has zero frequency.
The gravity factor comes from the frozen geometry; positivity is part of GP2's domain. -/
noncomputable def Mode.lowest : Mode → ℝ
  | .electric _ | .flavour _ => π
  | .inertia _ | .chargeCoupling _ => 1
  | .gravity _ F => √F
  | .colour _ => 1 / 2
  | .spin l => if l = 0 then 0 else √3

/-- DERIVED on the seven spatial spectra. -/
theorem lowest_le_factor (i : Mode) : i.lowest ≤ i.factor := by
  cases i with
  | electric n | flavour n =>
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
    simpa [Mode.lowest, Mode.factor] using mul_le_mul_of_nonneg_right hn Real.pi_pos.le
  | inertia n | chargeCoupling n =>
    change (1 : ℝ) ≤ n
    exact_mod_cast n.pos
  | gravity n F =>
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
    simpa [Mode.lowest, Mode.factor] using mul_le_mul_of_nonneg_right hn (sqrt_nonneg F)
  | colour k => exact colour_lowest k
  | spin l =>
    by_cases h : l = 0
    · simp [Mode.lowest, Mode.factor, h]
    · simpa [Mode.lowest, h] using (spin_lowest l (by omega)).1

open CollapseFromObservation.Trips in
/-- B. A finite electric wave making its own value-plane trips gains its integer count
from the certified TRIP-1 theorem. ANCHOR-EXT: provisional OBSERVED. TURN-Q, internal
route extension, physical phase and completeness reading: UNTRACED. The inequality is
the electric Form's signed modal bound. -/
theorem trip_electric_minimum {s w E : ℝ} (hs : 0 < s) {M : ℕ}
    (X P : Fin M → ℝ × ℝ) {R : TripRoutes}
    (hPhase : TripPhase s (∫ t in (0 : ℝ)..(2 * π), turnOneForm X P t) R)
    (hExists : R.WaveExists) (hForm : |circulation X P| * w ≤ E) :
    ∃ m : ℤ, circulation X P = m * s ∧ |(m : ℝ)| * s * w ≤ E := by
  obtain ⟨m, hm⟩ := (electric_whole_turn hs.ne' X P hPhase).2.mp hExists
  exact ⟨m, hm, by simpa [hm, abs_mul, abs_of_pos hs] using hForm⟩

/-- E. A certified minimum and its store energy fix size by equality. For an arbitrary
preparation the excess energy is another unknown. Mathematics on the specified closing. -/
theorem minimum_energy_inverse {K E r : ℝ} (hr : 0 < r) (hE : 0 < E)
    (hMinimum : E = K / r) : r = K / E := (size_floor hr hE).2.mp hMinimum

open Pilot.P.Constants in
/-- E. For the historical comparison the same oil and voltage rows give the same
electric numerator at fixed C. Reuses the pilot's sQ inverse. OBSERVED instrument rows,
IMPORT apparatus reductions and UNTRACED primitive-step identification (manuscript §3.5). -/
theorem historical_electric_numerator (θ φ : Idx → ℝ) (C : ℝ)
    (hOil : Pilot.Lin.dot (row .oil) θ = Pilot.Lin.dot (row .oil) φ)
    (hVoltage : Pilot.Lin.dot (row .voltage) θ = Pilot.Lin.dot (row .voltage) φ) :
    π * exp (θ .sQ) * C = π * exp (φ .sQ) * C := by
  rw [Pilot.Fixes.Constants.sQ θ φ hOil hVoltage]

end InternalWaveSpeed
