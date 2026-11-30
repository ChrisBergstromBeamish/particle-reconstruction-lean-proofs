import InternalWaveSpeed.RestEnergy
import Pilot.P.ManualFlavour

/-!
# Identifiability on the actual frozen observation predicate

HINT, 30 November 2026, msg_860: "Yeah, what sets the length and frequency of an internal wave? My intuition is that the wave is vibrating at a speed of C, but this is just a guess."

All changes below are joint changes of unmeasured quantities. They preserve C itself,
every historical reading, every resolved charge and spin, every individual flavour beat
and every supplied total. They use the frozen predicate directly, including its units.
-/

namespace InternalWaveSpeed

open Real Quarks.Core.Evidence Quarks.Core.Types.Common

/-- SPEED-C in the ledger's log coordinates, HINT. Colour has rate ν_C = C/a_C.
Spin's effective radius is defined by the rate; SIZE-S is UNTRACED for a physical ruler. -/
def CommonSpeed (θ : Theta) : Prop :=
  θ.c .vQ = θ.c .C ∧ θ.c .vF = θ.c .C ∧ θ.c .vI = θ.c .C ∧
  θ.c .vG = θ.c .C ∧ θ.c .cE = θ.c .C ∧ θ.c .νC = θ.c .C - θ.c .aC

/-- The six source lengths and the spin length C/Ω in the same internal ruler units. -/
def logSize (θ : Theta) : Store → ℝ
  | .electric => θ.c .LQ
  | .colour => θ.c .aC
  | .flavour => θ.c .LF
  | .spin => θ.c .C - θ.c .ΩS
  | .inertia => θ.c .aI
  | .gravCoupling => θ.c .aG
  | .chargeCoupling => θ.c .RE

/-- Floors for actual store energies on the tagged roster; zeros can encode unconstrained
stores. Each numerator uses only its own action, shape factor and C. Its physical
identification is conditional on the Form, tagged ownership and chosen whole comparison. -/
def Floors (K : Whole → Store → ℝ) (θ : Theta) : Prop :=
  ∀ w s, K w s / exp (logSize θ s) ≤ θ.storeEnergy w s

/-- Enlarge each size by two at fixed C, halve the two rate constants, double the
unresolved flavour gaps. All store energies, shares, ownership and binding are retained. -/
noncomputable def twiceSize (θ : Theta) : Theta := { θ with
  c := fun x => match x with
    | .LQ | .aC | .LF | .aI | .aG | .RE => θ.c x + log 2
    | .νC | .ΩS => θ.c x - log 2
    | _ => θ.c x
  gap := fun w => 2 * θ.gap w }

/-- E. The same integer dilation preserves even the *individual* beat rates. WINDOWS
(IMPORT), MX-P05 (IMPORT) and MX-P06 (UNTRACED) apply to their experimental interpretation. -/
theorem twiceSize_spacing (θ : Theta) : Obs.spacing (twiceSize θ) = Obs.spacing θ / 2 := by
  unfold Obs.spacing
  change π * exp (θ.c .vF - (θ.c .LF + log 2)) = _
  rw [← sub_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

/-- E. All rows of the frozen predicate and any supplied whole rest energies survive.
OBSERVED roster, IMPORT evaluations and historical reductions have the labels of edition 1.
STORE-COUNT is the inventory identification (OP02-E3). -/
theorem twiceSize_agrees {d : Data} {θ : Theta} (h : Agrees d θ) : Agrees d (twiceSize θ) := by
  intro r
  cases r with
  | anchor a =>
    change Obs.anchor a (twiceSize θ) = _
    rw [← h (.anchor a)]
    apply Finset.sum_congr rfl
    intro x _
    cases a <;> cases x <;> simp [Obs.anchorRow, twiceSize]
  | window s =>
    intro lu hrow
    obtain ⟨hg, hlo, hhi⟩ := h (.window s) lu hrow
    have he : ((twiceSize θ).gap s : ℝ) * Obs.spacing (twiceSize θ) =
        θ.gap s * Obs.spacing θ := by
      rw [twiceSize_spacing]
      change ((2 * θ.gap s : ℕ) : ℝ) * _ = _
      push_cast
      ring
    rw [he]
    exact ⟨by change 1 ≤ 2 * θ.gap s; omega, hlo, hhi⟩
  | charge w => exact h (.charge w)
  | spin w => exact h (.spin w)
  | restEnergy w => exact h (.restEnergy w)

/-- E. In particular the spin and colour rate relations continue to hold at the new
sizes. SPEED-C (HINT) is the same hypothesis at the two points. -/
theorem twiceSize_speed {θ : Theta} (h : CommonSpeed θ) : CommonSpeed (twiceSize θ) := by
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by
    change θ.c .νC - log 2 = θ.c .C - (θ.c .aC + log 2)
    linarith only [h.2.2.2.2.2]⟩

/-- E. Every size changes at once, including spin's effective length. -/
theorem twiceSize_lengths (θ : Theta) (s : Store) :
    exp (logSize (twiceSize θ) s) = 2 * exp (logSize θ s) := by
  have h : logSize (twiceSize θ) s = logSize θ s + log 2 := by
    cases s <;> simp [logSize, twiceSize]
    ring
  rw [h, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]

/-- E. Strong non-identification with SPEED-C and *all* the named nonnegative floors
included. The partner keeps measured rows, ownership, individual store energies, binding
and C. Each of the seven sizes differs. Applies also if a particular cap is known. -/
theorem size_partner {d : Data} {θ : Theta} {K : Whole → Store → ℝ}
    (hRows : Agrees d θ) (hSpeed : CommonSpeed θ) (hFloor : Floors K θ)
    (hK : ∀ w s, 0 ≤ K w s) :
    ∃ φ, Agrees d φ ∧ CommonSpeed φ ∧ Floors K φ ∧ φ.c .C = θ.c .C ∧
      φ.storeEnergy = θ.storeEnergy ∧ φ.owned = θ.owned ∧ φ.binding = θ.binding ∧
      ∀ s, exp (logSize θ s) < exp (logSize φ s) := by
  refine ⟨twiceSize θ, twiceSize_agrees hRows, twiceSize_speed hSpeed, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · intro w s
    rw [twiceSize_lengths]
    have hp := exp_pos (logSize θ s)
    exact (div_le_div_of_nonneg_left (hK w s) hp (by linarith)).trans (hFloor w s)
  · intro s
    rw [twiceSize_lengths]
    linarith [exp_pos (logSize θ s)]

/-- E. Exact spin eigenchannel energy also survives doubled size: the independent integer
action count doubles. Degree and axial representation label remain fixed. Physical use
requires the admitted C-LIFT/C-DOMAIN family (UNTRACED). -/
theorem spin_energy_partner (n : ℕ) (s ω : ℝ) :
    ((2 * n : ℕ) : ℝ) * s * (ω / 2) = n * s * ω := by push_cast; ring

/-- D. A test in the opposite direction, at fixed C. Doubling both v_Q and L_Q
preserves every electric frequency and every ledger row while violating SPEED-C on Q.
The speed proposal is HINT. The observation forward maps have the same labels as
twiceSize_agrees. -/
theorem speed_not_forced {d : Data} {θ : Theta} (hRows : Agrees d θ) (hSpeed : CommonSpeed θ) :
    ∃ φ, Agrees d φ ∧ φ.c .C = θ.c .C ∧
      φ.c .vQ - φ.c .LQ = θ.c .vQ - θ.c .LQ ∧ φ.c .vQ ≠ φ.c .C := by
  let φ : Theta := { θ with c := fun x => match x with
    | .vQ | .LQ => θ.c x + log 2
    | _ => θ.c x }
  refine ⟨φ, ?_, rfl, by change _ + _ - (_ + _) = _; ring, ?_⟩
  · intro r
    cases r with
    | anchor a =>
      change Obs.anchor a φ = _
      rw [← hRows (.anchor a)]
      apply Finset.sum_congr rfl
      intro x _
      cases a <;> cases x <;> simp [φ, Obs.anchorRow]
    | window w => exact hRows (.window w)
    | charge w => exact hRows (.charge w)
    | spin w => exact hRows (.spin w)
    | restEnergy w => exact hRows (.restEnergy w)
  · change θ.c .vQ + log 2 ≠ θ.c .C
    rw [hSpeed.1]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end InternalWaveSpeed
