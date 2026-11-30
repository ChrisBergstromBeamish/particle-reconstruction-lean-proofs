import CollapseFromObservation.DomainObservation

/-!
# DOMAIN-1 open physical identifications

These proposition definitions state targets for independent constructions in the Geometry,
Granularity and Collapse. The two domains are alternatives for the same trip-survival question.
Each target is stated on preparations and returns supplied independently of the proposed test.
-/

namespace CollapseFromObservation.Domain.Targets

variable {W : Type*} {k n : ℕ}

/-- D-SPACE as a physical identification on the prepared domain. -/
def SpaceDomain_goal (prepared survives : W → Prop) (returns : W → Fin 7 → ℂ) : Prop :=
  ∀ w, prepared w → (survives w ↔ DSpace (returns w))

/-- D-JOINT as a physical identification on the same prepared domain. -/
def JointDomain_goal (prepared survives : W → Prop) (whole : W → ℂ) : Prop :=
  ∀ w, prepared w → (survives w ↔ DJoint (whole w))

/-- Identify the return of a physical simultaneous repeat of the seven spaces. -/
def ProductReturn_goal (prepared : W → Prop) (returns : W → Fin 7 → ℂ) (whole : W → ℂ) : Prop :=
  ∀ w, prepared w → ProductReturn (returns w) (whole w)

/-- Identify which actual tagged waves of a supported endpoint have their own trips. -/
def TaggedDomain_goal (supported : W → Prop) (parts : W → Fin k → Fin n → ℂ)
    (tested : W → (Fin n → ℂ) → (Fin 7 → ℂ) → Prop) (a : Fin 7) (s : ℝ) : Prop :=
  ∀ w, supported w → PartOwnsTrip (tested w) a s (parts w)

/-- Relate independently obtained terminal actions and the registered places. -/
def Readout_goal (resolved : W → Prop) (terminal : W → Fin k → ℝ)
    (click : W → Fin k → Prop) (s : ℝ) : Prop :=
  ∀ w, resolved w → ReadsLocalUnit s (terminal w) (click w)

/-- Test the physical interaction's actual support, in the units of the responding wave. -/
def DetectorTransfer_goal (s : ℝ) (response : (Fin k → ℝ) → (Fin k → ℝ) → Prop) : Prop :=
  DetectorTransfer s response

end CollapseFromObservation.Domain.Targets
