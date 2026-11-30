import MinimumScale.Bridge
import MinimumScale.Geometric
import MinimumScale.Units

/-!
# Uncertified physical targets

HINT, msg_714: "Yes, and remember that our premise that it collapses everywhere at once
and separately in each internal dimension"
HINT, msg_865: "The science can tell us, but we need a standing wave in all internal
dimensions, and it can't interfere with itself in the past and future."

These propositions take the physical event, whole-family domain, actual configurations
and independently registered readings as inputs. No theorem here certifies a target.
-/

namespace MinimumScale.Targets

open MeasureTheory
open Geometric

/-- The comparison profile and translation have to come from the actual event. -/
def eventProfiles {T : Type*} (accepted : Set T) (old next : T → L2)
    (gradient : T → Fin 4 → L2) (step : T → X) : Prop :=
  ∀ z ∈ accepted, H1 (old z) (gradient z) ∧ ‖old z‖ = 1 ∧
    (∀ᵐ x, 0 ≤ old z x) ∧ next z = Geometric.translate (step z) (old z) ∧
    overlap (old z) (step z) = 0

/-- Arithmetic calibrates a primitive reading once this physical spectrum is identified. -/
def sameActionDomain (physicallyComplete : Set ℝ) (s : ℝ) : Prop :=
  Action.tripReadings s = physicallyComplete

/-- Domain, positive ruler and class-wide tensor cap for a physical four-length. -/
def uniformGeometry {T : Type*} (accepted : Set T) (gradient : T → Fin 4 → L2)
    (distance : X → ℝ) : Prop :=
  ∃ Λ : ℝ, 0 < Λ ∧ ∀ z ∈ accepted, ∀ a, quad (gradient z) a ≤ Λ ^ 2 * distance a ^ 2

/-- A3–A7 on an independently identified class of accepted processes in one space. -/
def physicalComparison {ι T : Type*} [MeasurableSpace ι] {μ : Measure ι}
    (accepted : Set T) (P : T → MS.Packet μ) (next : T → ι → ℂ)
    (x : T → MS.Space) (t : T → ℝ) (c : ℝ) : Prop :=
  ∃ cap ηmax : ℝ, 0 < cap ∧ ηmax < 1 ∧ ∀ z ∈ accepted,
    (∀ j, next z j = (P z).b j * MS.Packet.phasor ((P z).phase (x z) (t z) j)) ∧
    ‖(P z).pairing (x z) (t z)‖ ≤ ηmax ∧
    (∀ j, ‖(P z).k j‖ ≤ (P z).ω j / c) ∧ 0 < (P z).E ∧ (P z).E ≤ cap

/-- A8 and P7 need the entire supported transition, on its actual preparation. -/
def actualSuccessor {T : Type*} (supported closes balances compared : T → Prop) : Prop :=
  ∃ z, supported z ∧ closes z ∧ balances z ∧ compared z

/-- A reading on an indexed vibration, with a known factor and a registered clock/ruler. -/
def vibrationRegistration (u : Units.Triple) (r : Units.Reading) (factor measured : ℝ) : Prop :=
  0 < factor ∧ 0 < measured ∧ measured = factor * r.value u

end MinimumScale.Targets
