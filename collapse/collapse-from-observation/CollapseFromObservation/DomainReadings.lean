import CollapseFromObservation.TripsWholeTurn

/-!
# The two domains of the whole-unit test

HINT, 30 November 2026, msg_865: "The science can tell us, but we need a standing wave in all internal dimensions, and it can't interfere with itself in the past and future. There's a (very unlikely) chance that a pattern in a single dimension or space (a subset of the full standing wave) can exist if and only iff it's part of a larger standing wave (frequency components cancel in that one wave but are carried by other internal spaces), but it doubt it. But, we need to allow for this idea."

The seven entries are electric, colour, flavour, spin, inertia, gravitational coupling and charge
coupling, in that order. Each entry already belongs to a whole wave on one named cycle. Units
are local. The only quantity composed below is the dimensionless return on that cycle.
-/

open Finset Filter Topology

namespace CollapseFromObservation.Domain

open Trips

/-- D-SPACE, the main reading of the HINT. Each space's own complete wave returns in step. -/
def DSpace (u : Fin 7 → ℂ) : Prop := ∀ a, u a = 1

/-- D-JOINT, the allowed reading of the HINT. The complete configuration returns in step.
Its multiplier is supplied separately so this predicate imposes no composition law. -/
def DJoint (whole : ℂ) : Prop := whole = 1

/-- PRODUCT-RETURN (UNTRACED as physics). The selected repeats are traversed together and the
return for that traversal is the product of the seven returns. -/
def ProductReturn (u : Fin 7 → ℂ) (whole : ℂ) : Prop := whole = ∏ a, u a

/-- A test of one space with the other six returns fixed to unity. -/
def singleReturn (a : Fin 7) (z : ℂ) (i : Fin 7) : ℂ := if i = a then z else 1

theorem dSpace_single_iff (a : Fin 7) (z : ℂ) : DSpace (singleReturn a z) ↔ z = 1 := by
  constructor
  · intro h
    simpa [singleReturn] using h a
  · rintro rfl i
    simp [singleReturn]

/-- The trip multiplier closes in both time directions exactly at the same turns.
Reversing a repeat uses the inverse of that repeat's multiplier. -/
theorem both_repeats_iff {u : ℂ} (hu : ‖u‖ = 1) :
    ((∃ z : ℂ, z ≠ 0 ∧ Tendsto (geomAvg u) atTop (𝓝 z)) ∧
     (∃ z : ℂ, z ≠ 0 ∧ Tendsto (geomAvg u⁻¹) atTop (𝓝 z))) ↔ u = 1 := by
  have hi : ‖u⁻¹‖ = 1 := by simp [hu]
  rw [geomAvg_limit_ne_zero_iff hu, geomAvg_limit_ne_zero_iff hi]
  simp

/-- TRIP-1, applied to the seven local families of routes. -/
theorem dSpace_iff_trip_waves {u : Fin 7 → ℂ} (R : Fin 7 → TripRoutes)
    (hu : ∀ a, ‖u a‖ = 1) (hR : ∀ a, (R a).EachTrip (u a)) :
    DSpace u ↔ ∀ a, (R a).WaveExists :=
  forall_congr' fun a => ((R a).waveExists_iff (hu a) (hR a)).symm

/-- TRIP-1, applied once to the complete joint return. -/
theorem dJoint_iff_trip_wave {whole : ℂ} (R : TripRoutes) (hu : ‖whole‖ = 1)
    (hR : R.EachTrip whole) : DJoint whole ↔ R.WaveExists :=
  (R.waveExists_iff hu hR).symm

theorem dSpace_iff_lattices (s J : Fin 7 → ℝ) (hs : ∀ a, 0 < s a) :
    DSpace (fun a => turnFactor (J a / s a)) ↔ ∀ a, ∃ m : ℤ, J a = m * s a :=
  forall_congr' fun a => (turnFactor_div_eq_one_iff _ _).trans (wholeTurn_iff (hs a).ne')

theorem dJoint_iff_lattice {s J : ℝ} (hs : 0 < s) :
    DJoint (turnFactor (J / s)) ↔ ∃ m : ℤ, J = m * s :=
  (turnFactor_div_eq_one_iff _ _).trans (wholeTurn_iff hs.ne')

theorem dSpace_imp_dJoint {u : Fin 7 → ℂ} {whole : ℂ} (hp : ProductReturn u whole)
    (h : DSpace u) : DJoint whole := by
  unfold DJoint
  rw [hp]
  exact Finset.prod_eq_one fun a _ => h a

/-- Exact difference for arbitrary specified returns under PRODUCT-RETURN. -/
theorem product_joint_only_iff {u : Fin 7 → ℂ} {whole : ℂ} (hp : ProductReturn u whole) :
    (DJoint whole ∧ ¬ DSpace u) ↔ (∏ a, u a) = 1 ∧ ∃ a, u a ≠ 1 := by
  change whole = ∏ a, u a at hp
  simp only [DJoint, DSpace, hp, not_forall]

theorem turnFactor_add (x y : ℝ) : turnFactor (x + y) = turnFactor x * turnFactor y := by
  unfold turnFactor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Only dimensionless turns are added in this identity. -/
theorem product_turnFactors {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    (∏ i ∈ S, turnFactor (x i)) = turnFactor (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [turnFactor]
  | insert i S hi ih => simp [hi, ih, turnFactor_add]

theorem phase_joint_only_iff (x : Fin 7 → ℝ) {whole : ℂ}
    (hp : ProductReturn (fun a => turnFactor (x a)) whole) :
    (DJoint whole ∧ ¬ DSpace (fun a => turnFactor (x a))) ↔
      (∃ m : ℤ, ∑ a, x a = m) ∧ ∃ a, ¬ ∃ n : ℤ, x a = n := by
  rw [product_joint_only_iff hp, product_turnFactors, turnFactor_eq_one_iff]
  simp only [ne_eq, turnFactor_eq_one_iff]

end CollapseFromObservation.Domain
