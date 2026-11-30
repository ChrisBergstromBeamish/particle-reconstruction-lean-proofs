import CollapseFromObservation.AlwaysCollapse
import CollapseFromObservation.Bridge
import CollapseFromObservation.Chances

set_option linter.style.header false

/-!
# Targets: the goals stated and not proved (not certified)

Each goal is a `def <Name>_goal : Prop`. None is proved, assumed or used by a certified theorem.
Each is what a derivation from the three objects (Geometry, Granularity, Collapse) and raw
observations would have to supply. Where a goal needs an object the documents do not yet define,
that object is an explicit argument (the outcome relation of a Collapse on a correlated
configuration, the class of collapses without observation, the chance function); the goal is then
to be proved for the object once it is derived, not for an arbitrary one.

What is not yet understood (rule 10), goal by goal:
* `FibreData_goal`: how the Collapse's map on one internal space acts when that space's wave is
  correlated with another particle's (the component map `π_b C^{(a)}` of I03-SPACE), and whether
  its outcome data on that space is made of admitted complete waves.
* `WholesAreParts_goal`: for two or more units, whether the admitted wholes of an outcome are the
  parts the photon distinguishes.
* `PhaseRetained_goal`: whether the selected part keeps its phase (C-END's last clause), which the
  counts do not need.
* `AlwaysCollapseFamily_goal`: whether every collapse without an observation is a centre shift of
  the documented family (PAP1-21).
* `ChanceRule_goal`: whether the chance of an outcome is a function of its part's share alone, the
  same for every partition, with exclusive outcomes adding.
-/

open Finset

namespace CollapseFromObservation.Targets

open CollapseFromObservation

/-- **Goal (R leaf FIBRE-DATA).** For the Collapse's outcome relation `IsOutcome` on a configuration
correlated with a photon (to be derived; the documents do not define it), every outcome satisfies
FIBRE-DATA. Proving it would close Part 3 for one unit with `one_unit_outcome_is_placement`. -/
def FibreData_goal (s : ℝ)
    (IsOutcome : (n m k : ℕ) → (Fin k → Fin n → ℂ) → (Fin k → Fin m → ℂ) → Prop) : Prop :=
  ∀ (n m k : ℕ) (b : Fin k → Fin n → ℂ) (φ : Fin k → Fin m → ℂ),
    IsOutcome n m k b φ → FibreData s (occ (joint b φ))

/-- **Goal (R leaf WHOLES-ARE-PARTS).** For the same outcome relation, every part of an outcome
carries a whole number of units. With `outcome_on_wholesAreParts` it would give Part 2's count for
every `N`. `two_units_fibreData_allows_fractional_parts` proves it does not follow from
FIBRE-DATA. -/
def WholesAreParts_goal (s : ℝ)
    (IsOutcome : (n m k : ℕ) → (Fin k → Fin n → ℂ) → (Fin k → Fin m → ℂ) → Prop) : Prop :=
  ∀ (n m k : ℕ) (b : Fin k → Fin n → ℂ) (φ : Fin k → Fin m → ℂ),
    IsOutcome n m k b φ → WholesAreParts s b

/-- **Goal (C-END's phase clause).** For an outcome relation between the incoming parts `b` and the
outgoing parts `b'`, the part that receives the whole keeps its phase: it is a positive multiple of
the incoming part. Not needed for any count of this library. -/
def PhaseRetained_goal
    (IsOutcome : (n k : ℕ) → (Fin k → Fin n → ℂ) → (Fin k → Fin n → ℂ) → Prop) : Prop :=
  ∀ (n k : ℕ) (b b' : Fin k → Fin n → ℂ), IsOutcome n k b b' →
    ∀ l, b' l ≠ 0 → ∃ c : ℝ, 0 < c ∧ b' l = (c : ℂ) • b l

/-- **Goal (the collapse that happens all the time).** Every collapse without an observation, in a
class `IsAlwaysCollapse` to be derived, is a centre shift of the documented family (PAP1-21). With
`centreShift_leaves_shares_free` it would extend Part 1's result to every such collapse. -/
def AlwaysCollapseFamily_goal (Y : Type*) [AddCommGroup Y]
    (IsAlwaysCollapse : (Y → ℂ) → (Y → ℂ) → Prop) : Prop :=
  ∀ W W' : Y → ℂ, IsAlwaysCollapse W W' → ∃ (D : Y) (ϑ : Y → ℝ), W' = centreShift D ϑ W

/-- **Goal (the chance premises).** The chance function of the Collapse (to be derived) satisfies
the three premises of `chance_eq_share`. -/
def ChanceRule_goal (h : ℝ → ℝ) : Prop :=
  ChanceMerge h ∧ ChanceNonneg h ∧ ChanceCertain h

end CollapseFromObservation.Targets
