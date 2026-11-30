import InternalWaveSpeed.OnFile

/-!
# Uncertified physical targets

HINT, msg_860 (30 November 2026): "My intuition is that the wave is vibrating at a speed of C, but this is just a guess."
These predicates state missing physical implications. The certified library does not
import this module. No proof or constant witnessing a target is included.
-/

namespace InternalWaveSpeed.Targets

open Quarks.Core.Evidence

/-- A. For a registered physical speed on a space, derive SPEED-C on actual preparations
from the objects or distinguish speeds by an independently registered wavelength and period. -/
def speed_from_objects {X : Type*} (prepared : X → Prop) (speed : X → ℝ) (C : ℝ) : Prop :=
  ∀ x, prepared x → SpeedC (speed x) C

/-- B. Unselected turns on colour, flavour, inertia and the two receivers, or a spin
family outside the stated lift. Identify the cycle (including its return character),
the comparison quantity and its physical unit on complete preparations. This predicate
is for an integer-action candidate with positive return. -/
def complete_action {X : Type*} (complete : X → Prop) (J : X → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ ∀ x, complete x → ∃ m : ℤ, J x = m * s

/-- B. A single signed colour circuit instead gives the half-offset target on TRIP-SIGN. -/
def colour_signed_circuit {X : Type*} (complete : X → Prop) (J : X → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ ∀ x, complete x → ∃ m : ℤ, J x = ((m : ℝ) + 1 / 2) * s

/-- C,D. Which named stores are independently owned by a particular tag, with which
energies and signed binding? A number or upper limit for the whole alone cannot supply
this inventory. Include any correlations in the allowed set of inventories. -/
def tagged_inventory {W : Type*} (D : W → ℝ) (allowed : W → (Store → ℝ) → ℝ → Prop) : Prop :=
  ∀ w, ∃ e b, allowed w e b ∧ D w = (∑ s, e s) + b

/-- E. Register an actual metric ruler for spin on top of the effective length C/Ω. -/
def physical_spin_radius (independentRadius C Ω : ℝ) : Prop :=
  0 < independentRadius ∧ independentRadius * Ω = C

end InternalWaveSpeed.Targets

namespace InternalWaveSpeed.Targets

/-- SPEED-2, OP-G2. The prepared centres and their clock and velocity readings
are identified from the objects and the balances independently of the IP3 clock.
The predicate states the IP3 form as the candidate. A proof makes the finite-energy
ceiling DERIVED; a refutation (a different derived clock) moves any ceiling to where
the derived centre equations leave no finite energy. Only the positive carried-energy
domain is asked for here. -/
def clock_from_conservation {X : Type*} (balancedCentre : X → Prop)
    (restEnergy clockRate velocity : X → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x, balancedCentre x → 0 < restEnergy x →
    0 < clockRate x ∧ (clockRate x) ^ 2 = 1 - (velocity x / C) ^ 2

/-- SPEED-2. Compare the optical timing and centre-clock inverses on independently
registered rulers and ticks. RP premise 2 currently supplies their identification. -/
def optical_clock_match (cOpt V q : ℝ) : Prop :=
  0 < cOpt ∧ 0 < q ∧ q < 1 ∧ cOpt = |V| / Real.sqrt (1 - q ^ 2)

end InternalWaveSpeed.Targets

namespace InternalWaveSpeed.Targets

/-- SPEED-3(a). Both predicates denote independently calibrated instrument
channels on the specified preparation and indexed space. The rate uses its own
clock. Each channel carries its experimental uncertainty and eligibility.
The predicate records the output form only. Its content lies in what supplies
`metricReading` and `ownRateReading`, which must be the calibrated channels. -/
def measured_mode_pair {W : Type*} (prepared : W → Prop) (i : Mode)
    (metricReading ownRateReading : W → Mode → ℝ → Prop) : Prop :=
  i.domain ∧ 0 < i.factor ∧ ∃ w r ω, prepared w ∧ 0 < r ∧ 0 < ω ∧
    metricReading w i r ∧ ownRateReading w i ω

/-- SPEED-3(b). For a nonempty class of tagged wholes, obtain the principal
symbol from the objects in independently identified product rulers and clocks.
The supplied physical symbol is the output of that construction.
The predicate records the output form only. Its content lies in what supplies
`principal`, which must be the construction from the objects. Its external block is
PRODUCT-EXT (IMPORT, local special relativity on M³,¹); deriving it from the objects
would derive the IP3 clock (OP-G2). -/
def product_symbol_from_objects {W : Type*} (prepared : W → Prop) (C : W → ℝ)
    (principal : W → ℝ → (Fin 3 → ℝ) → (Quarks.Core.Evidence.Store → ℝ) → ℝ) : Prop :=
  (∃ w, prepared w) ∧ ∀ w, prepared w → 0 < C w ∧ ∀ τ k l,
    principal w τ k l = τ ^ 2 - (C w) ^ 2 * ((∑ j, k j ^ 2) + ∑ s, l s ^ 2)

end InternalWaveSpeed.Targets
