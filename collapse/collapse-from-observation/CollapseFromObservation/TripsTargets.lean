import CollapseFromObservation.TripsColour
import CollapseFromObservation.TripsFibreData

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# TRIP-1 targets: the goals stated and not proved (not certified)

Each goal is a `def <Name>_goal : Prop`. None is proved, assumed or used by a certified theorem.
Each is what a derivation from the three objects (Geometry, Granularity, Collapse) and raw
observations would have to supply. Where a goal needs an object the documents do not yet define,
that object is an explicit argument (the multiplier of one trip, the outcome relation on a
correlated configuration); the goal is to be proved for the object once it is derived, not for an
arbitrary one.

What is not yet understood (rule 10), goal by goal:
* `TripPhase_goal`: why one trip round an internal turn adds the phase "action ÷ s" (TRIP-PHASE,
  AP1's clock along each path, PAP1-8, in action form).
* `TripDomain_goal`: which waves make the trips of an internal space when its wave is correlated
  with another particle's: the orthogonal waves of that space's own data (ORTH-TRIPS) or the joint
  wave as one.
* `ColourTurn_goal`: which cycle of the colour space is its internal turn, among the four the
  sources name.
* `CircleTurn_goal`: the same for inertia, gravitational coupling and charge coupling, among the
  cycles their documents name.
-/

open Finset Real

namespace CollapseFromObservation.Trips.Targets

open CollapseFromObservation CollapseFromObservation.Trips

/-- **Goal (TRIP-PHASE).** For the multiplier `tripMultiplier w` of one trip of the wave `w` round its
internal turn (to be derived from the Geometry; the documents do not define it) and the action
`turnAction w` of that trip, every trip multiplies the contribution by `e^{i·action/s}`, times the
turn's own return of the wave `turnReturn w`. Proving it would turn every `PROVED ON TRIP-PHASE`
result of this library into a result on the anchor alone. -/
def TripPhase_goal {W : Type*} (s : ℝ) (tripMultiplier turnReturn : W → ℂ) (turnAction : W → ℝ) :
    Prop :=
  ∀ w, tripMultiplier w = turnReturn w * Complex.exp (((turnAction w / s : ℝ) : ℂ) * Complex.I)

/-- **Goal (TRIP-DOMAIN, R).** For the Collapse's outcome relation `IsOutcome` on a configuration
correlated with a photon (to be derived), the observed data of every outcome is made of orthogonal
waves, each surviving its own trips (`OrthTrips`). For outcomes with zero-pairing tags and orthogonal
parts this is COLLAPSE-1's `WholesAreParts_goal` in the words of trips
(`orthTrips_iff_fibreDataOrth`, `fibreDataOrth_iff_wholesAreParts`). With
`orthTrips_one_unit_placement` and `orthTrips_placements` it would close COLLAPSE-1's Part 3 for
every number of units. -/
def TripDomain_goal (s : ℝ)
    (IsOutcome : (n m k : ℕ) → (Fin k → Fin n → ℂ) → (Fin k → Fin m → ℂ) → Prop) : Prop :=
  ∀ (n m k : ℕ) (b : Fin k → Fin n → ℂ) (φ : Fin k → Fin m → ℂ),
    IsOutcome n m k b φ → OrthTrips s (occ (joint b φ))

/-- **Goal (the colour internal turn).** The multiplier of one colour trip (to be derived) is the
one TRIP-PHASE gives on one of the candidate cycles: the four of the sources, III-14's `J_C`
(`e^{2πiJ_C/s}`), the return through `4π` (`2J_C`), the common phase (`I_C`) and the full temporal
return (`2E_C/ν`); or the fifth, the circuit through `2π` with its return `−1` on TRIP-SIGN
(`−e^{2πiJ_C/s}`). The goal states the disjunction; which disjunct holds is the stop of Part C. -/
def ColourTurn_goal (s ν : ℝ) (colourTripMultiplier : Finset ℤ → (ℤ → ℂ) → ℂ) : Prop :=
  (∀ S c, colourTripMultiplier S c =
      Complex.exp (((2 * π * colourJ S c / s : ℝ) : ℂ) * Complex.I)) ∨
  (∀ S c, colourTripMultiplier S c =
      -Complex.exp (((2 * π * colourJ S c / s : ℝ) : ℂ) * Complex.I)) ∨
  (∀ S c, colourTripMultiplier S c =
      Complex.exp (((2 * π * (2 * colourJ S c) / s : ℝ) : ℂ) * Complex.I)) ∨
  (∀ S c, colourTripMultiplier S c =
      Complex.exp (((2 * π * colourI S c / s : ℝ) : ℂ) * Complex.I)) ∨
  (∀ S c, colourTripMultiplier S c =
      Complex.exp (((2 * π * (2 * colourE ν S c / ν) / s : ℝ) : ℂ) * Complex.I))

/-- **Goal (the internal turn of a periodic circle space).** For inertia, gravitational coupling and
charge coupling, the multiplier of one trip (to be derived) is the one TRIP-PHASE gives on one of
the cycles the documents name: the common phase (`Q = ∑|b_j|²`), the time return (`E/ν =
∑ n_j|b_j|²`), or the translation round the circle (`∑ k_j|b_j|²`). -/
def CircleTurn_goal {ι : Type*} [Fintype ι] (s : ℝ) (deg : ι → ℕ) (k : ι → ℤ)
    (tripMultiplier : (ι → ℂ) → ℂ) : Prop :=
  (∀ b, tripMultiplier b =
      Complex.exp (((2 * π * (∑ j, Complex.normSq (b j)) / s : ℝ) : ℂ) * Complex.I)) ∨
  (∀ b, tripMultiplier b =
      Complex.exp (((2 * π * (∑ j, (deg j : ℝ) * Complex.normSq (b j)) / s : ℝ) : ℂ) *
        Complex.I)) ∨
  (∀ b, tripMultiplier b =
      Complex.exp (((2 * π * (∑ j, (k j : ℝ) * Complex.normSq (b j)) / s : ℝ) : ℂ) * Complex.I))

end CollapseFromObservation.Trips.Targets
