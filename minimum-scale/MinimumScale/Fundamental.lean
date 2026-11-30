import Mathlib.Order.WellFounded
import MinimumScale.Action
import MinimumScale.Forms
import InternalWaveSpeed.SpeedUnit

/-!
# Derivations, physical units and the observations that fix them

HINT, msg_75, 13 November 2026 (message locator, no ruling ID supplied):
"It should also be noted that all derivations need to be anchored to an anchanor.
Otherwise, we get into an infinite derivation loop."

HINT, msg_876, 30 November 2026 (message locator, no ruling ID supplied):
"Sure, but I think we need to explain this anchors are anchors, not proofs"

One observer uses the positive length, time and energy units of MIN-1. All modal
quantities below refer to one index on one internal space at a time. Planck's
action is OBSERVED, used as the anchor (msg_874). C as speed unit is HINT
(msg_872). The physical selections of the seven free Forms are UNTRACED.
-/

namespace MinimumScale.Fundamental

open MinimumScale.Units InternalWaveSpeed

/-- An arrow points from a prerequisite to a quantity derived using it. -/
def Underived {X : Type*} (R : X → X → Prop) (x : X) : Prop := ∀ y, ¬ R y x

/-- Every accessible node reaches a leaf by finitely many prerequisite steps.
The starting node may already be a leaf. There is no finite-branching hypothesis. -/
theorem reaches_underived {X : Type*} {R : X → X → Prop} {x : X} (hx : Acc R x) :
    ∃ a, Relation.ReflTransGen R a x ∧ Underived R a := by
  induction hx with
  | intro x _ ih =>
    by_cases h : ∃ y, R y x
    · obtain ⟨y, hy⟩ := h
      obtain ⟨a, ha, hleaf⟩ := ih y hy
      exact ⟨a, ha.tail hy, hleaf⟩
    · exact ⟨x, .refl, fun y hy => h ⟨y, hy⟩⟩

theorem derivation_terminates {X : Type*} {R : X → X → Prop} (h : WellFounded R) (x : X) :
    (∃ a, Relation.ReflTransGen R a x ∧ Underived R a) ∧
    ¬ ∃ f : ℕ → X, f 0 = x ∧ ∀ n, R (f (n + 1)) (f n) :=
  ⟨reaches_underived (h.apply x), fun chain =>
    (not_acc_iff_exists_descending_chain.mpr chain) (h.apply x)⟩

/-- If there is no leaf, there is an infinite descent from *every* starting point. -/
theorem no_underived_infinite_chain {X : Type*} {R : X → X → Prop}
    (h : ∀ a, ¬ Underived R a) (x : X) :
    ∃ f : ℕ → X, f 0 = x ∧ ∀ n, R (f (n + 1)) (f n) := by
  apply not_acc_iff_exists_descending_chain.mp
  intro hx
  obtain ⟨a, _, ha⟩ := reaches_underived hx
  exact h a ha

/-- If no underived quantity is reachable from `x`, an infinite descent starts at `x`.
This is msg_75's alternative for one derivation. -/
theorem no_reachable_underived_infinite_chain {X : Type*} {R : X → X → Prop} {x : X}
    (h : ∀ a, Relation.ReflTransGen R a x → ¬ Underived R a) :
    ∃ f : ℕ → X, f 0 = x ∧ ∀ n, R (f (n + 1)) (f n) := by
  apply not_acc_iff_exists_descending_chain.mp
  intro hx
  obtain ⟨a, ha, hleaf⟩ := reaches_underived hx
  exact h a ha hleaf

inductive Anchor | action | speed | vibration deriving DecidableEq

inductive Quantity | input (a : Anchor) | length | time | energy

/-- Dependencies in MIN-1's actual evaluation order: use the registered channel
to invert for L, then T = L/C and E = s/T. The mode factor is dimensionless. -/
def Uses (r : Reading) (p : Quantity) : Quantity → Prop
  | .input _ => False
  | .length => p = .input .vibration ∨
      (r = .time ∧ p = .input .speed) ∨
      (r = .energy ∧ (p = .input .action ∨ p = .input .speed))
  | .time => p = .length ∨ p = .input .speed
  | .energy => p = .time ∨ p = .input .action

private def prereqDepth : Quantity → ℕ
  | .input _ => 0 | .length => 1 | .time => 2 | .energy => 3

theorem units_wellFounded (r : Reading) : WellFounded (Uses r) := by
  apply Subrelation.wf (r := fun p q => prereqDepth p < prereqDepth q) _ (measure prereqDepth).wf
  intro p q hp
  cases q <;> cases p <;> simp_all [Uses, prereqDepth]

theorem units_underived (r : Reading) (q : Quantity) :
    Underived (Uses r) q ↔ ∃ a, q = .input a := by
  cases q with
  | input a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ _ => id⟩
  | length => exact ⟨fun h => (h (.input .vibration) (Or.inl rfl)).elim, by simp⟩
  | time => exact ⟨fun h => (h .length (Or.inl rfl)).elim, by simp⟩
  | energy => exact ⟨fun h => (h .time (Or.inl rfl)).elim, by simp⟩

theorem unit_derivation_ends_at_anchor (r : Reading) (q : Quantity) :
    ∃ a, Relation.ReflTransGen (Uses r) (.input a) q := by
  obtain ⟨p, hp, hend⟩ := (derivation_terminates (units_wellFounded r) q).1
  obtain ⟨a, rfl⟩ := (units_underived r p).mp hend
  exact ⟨a, hp⟩

/-- The predicate `agree` specifies the body of observations in use. -/
def Forced {X : Type*} (agree statement : X → Prop) : Prop :=
  ∀ x, agree x → statement x

theorem partner_precludes_forcing {X Y : Type*} {agree : X → Prop} {value : X → Y}
    {x : X} (hx : agree x) (partner : ∃ z, agree z ∧ value z ≠ value x) (y : Y) :
    ¬ Forced agree (fun z => value z = y) := by
  rintro h
  obtain ⟨z, hz, hdiff⟩ := partner
  exact hdiff ((h z hz).trans (h x hx).symm)

/-- Raw radii, speeds, angular frequencies and action-normalized amplitudes on
the registered modes. No two spaces contribute to the same action or energy. -/
structure World where
  units : Triple
  radius : Mode → ℝ
  speed : Mode → ℝ
  omega : Mode → ℝ
  amplitude : Mode → ℂ

noncomputable def actionUnit (u : Triple) : ℝ := u.energy * u.time
noncomputable def speedUnit (u : Triple) : ℝ := u.length / u.time

/-- The MIN-1 changes of ruler, rate and action applied to the same indexed data. -/
noncomputable def World.atUnits (p : World) (u : Triple) : World where
  units := u
  radius i := (u.length / p.units.length) * p.radius i
  speed i := (speedUnit u / speedUnit p.units) * p.speed i
  omega i := (p.units.time / u.time) * p.omega i
  amplitude i := Real.sqrt (actionUnit u / actionUnit p.units) • p.amplitude i

def World.forms (p : World) : Prop :=
  ∀ i : Mode, i.domain → 0 < p.radius i ∧ 0 < p.speed i ∧ 0 ≤ p.omega i ∧
    Dispersion i (p.speed i) (p.radius i) (p.omega i)

/-- The same index, seam and frozen gravity factor on both sides. -/
theorem forms_at_units (p : World) (u : Triple) : (p.atUnits u).forms ↔ p.forms := by
  have hL := div_pos u.length_pos p.units.length_pos
  have hV : 0 < speedUnit u / speedUnit p.units :=
    div_pos (div_pos u.length_pos u.time_pos) (div_pos p.units.length_pos p.units.time_pos)
  have hT := div_pos p.units.time_pos u.time_pos
  have he : speedUnit u / speedUnit p.units / (u.length / p.units.length) =
      p.units.time / u.time := by
    unfold speedUnit
    field_simp [u.length_pos.ne', p.units.length_pos.ne', p.units.time_pos.ne', u.time_pos.ne']
  unfold World.forms
  apply forall_congr'
  intro i
  have hd := Forms.dispersion_iff i (p.speed i) (p.radius i) (p.omega i) hL hV
  rw [he] at hd
  simp only [World.atUnits, hd, mul_pos_iff_of_pos_left hL, mul_pos_iff_of_pos_left hV,
    mul_nonneg_iff_of_pos_left hT]

theorem forms_inhabited (u : Triple) : ∃ p : World, p.units = u ∧ p.forms := by
  refine ⟨⟨u, fun _ => 1, fun _ => 1, Mode.factor, fun _ => 1⟩, rfl, ?_⟩
  intro i hi
  exact ⟨zero_lt_one, zero_lt_one, factor_nonneg i, hi, by simpa using factor_sq i hi⟩

/-- Fractional position (including endpoints and seams) and clock phase of the selected mode. -/
theorem phase_profile_at_units {V : Type*} [SMul ℝ V] (shape : ℝ → V)
    (p : World) (u : Triple) (i : Mode) (x t a : ℝ) :
    a • shape ((u.length / p.units.length * x) / (p.atUnits u).radius i) =
      a • shape (x / p.radius i) ∧
    (p.atUnits u).omega i * (u.time / p.units.time * t) = p.omega i * t := by
  refine ⟨Forms.shape_symmetry shape (p.radius i) x a (div_pos u.length_pos p.units.length_pos), ?_⟩
  change p.units.time / u.time * p.omega i * (u.time / p.units.time * t) = _
  field_simp [p.units.time_pos.ne', u.time_pos.ne']

/-- The modal action and energy change by the action and energy unit factors. -/
theorem modal_rescaling (p : World) (u : Triple) (i : Mode) :
    ‖(p.atUnits u).amplitude i‖ ^ 2 =
        actionUnit u / actionUnit p.units * ‖p.amplitude i‖ ^ 2 ∧
    (p.atUnits u).omega i * ‖(p.atUnits u).amplitude i‖ ^ 2 =
        (u.energy / p.units.energy) * (p.omega i * ‖p.amplitude i‖ ^ 2) := by
  have hs : 0 < actionUnit u / actionUnit p.units :=
    div_pos (mul_pos u.energy_pos u.time_pos) (mul_pos p.units.energy_pos p.units.time_pos)
  have ha : ‖(p.atUnits u).amplitude i‖ ^ 2 = _ :=
    calc ‖(p.atUnits u).amplitude i‖ ^ 2
        = (Real.sqrt (actionUnit u / actionUnit p.units)) ^ 2 * ‖p.amplitude i‖ ^ 2 := by
          simp [World.atUnits, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            mul_pow]
      _ = actionUnit u / actionUnit p.units * ‖p.amplitude i‖ ^ 2 := by rw [Real.sq_sqrt hs.le]
  refine ⟨ha, ?_⟩
  rw [ha]
  change (p.units.time / u.time * p.omega i) * (_ / _ * _) = _
  unfold actionUnit
  field_simp [u.time_pos.ne', p.units.time_pos.ne', p.units.energy_pos.ne']

open CollapseFromObservation.Trips in
/-- Apply MIN-1's turn test to the same routes when both the unit and the reading
are expressed on the new action scale. Physical identification of the cycle is separate. -/
theorem turn_at_units (p : World) (u : Triple) (J : ℝ) (R : TripRoutes) :
    TripPhase (actionUnit u) (2 * Real.pi * ((actionUnit u / actionUnit p.units) * J)) R ↔
    TripPhase (actionUnit p.units) (2 * Real.pi * J) R := by
  have hs : 0 < actionUnit p.units := mul_pos p.units.energy_pos p.units.time_pos
  have hd : 0 < actionUnit u / actionUnit p.units := div_pos (mul_pos u.energy_pos u.time_pos) hs
  have he := Action.trip_scale R (actionUnit p.units) J hd
  rw [div_mul_cancel₀ (actionUnit u) hs.ne'] at he
  exact he

/-- Like-dimensional numerator and denominator have the same positive multiplier.
The two covariance equations concern the raw readings, before taking their ratio. -/
structure Ratio where
  numerator : World → ℝ
  denominator : World → ℝ
  factor : Triple → Triple → ℝ
  positive : ∀ u v, 0 < factor u v
  numerator_change : ∀ p u, numerator (p.atUnits u) = factor p.units u * numerator p
  denominator_change : ∀ p u, denominator (p.atUnits u) = factor p.units u * denominator p

/-- A zero denominator supplies no reading. -/
noncomputable def Ratio.read (R : Ratio) (p : World) : Option ℝ :=
  if R.denominator p = 0 then none else some (R.numerator p / R.denominator p)

theorem ratio_invariant (R : Ratio) (p : World) (u : Triple) :
    R.read (p.atUnits u) = R.read p := by
  simp [Ratio.read, R.numerator_change, R.denominator_change, (R.positive p.units u).ne',
    mul_div_mul_left _ _ (R.positive p.units u).ne']

/-- Any pure number, including a mathematical constant, can be included as a row. -/
noncomputable def Ratio.number (c : ℝ) : Ratio where
  numerator _ := c
  denominator _ := 1
  factor _ _ := 1
  positive _ _ := zero_lt_one
  numerator_change _ _ := (one_mul c).symm
  denominator_change _ _ := (one_mul 1).symm

/-- The observed mode radius relative to the reference ruler. -/
noncomputable def Ratio.relativeRadius (i : Mode) : Ratio where
  numerator p := p.radius i
  denominator p := p.units.length
  factor u v := v.length / u.length
  positive u v := div_pos v.length_pos u.length_pos
  numerator_change _ _ := rfl
  denominator_change p u := (div_mul_cancel₀ u.length p.units.length_pos.ne').symm

/-- The mode's squared normalized amplitude relative to the action unit. -/
noncomputable def Ratio.relativeAction (i : Mode) : Ratio where
  numerator p := ‖p.amplitude i‖ ^ 2
  denominator p := actionUnit p.units
  factor u v := actionUnit v / actionUnit u
  positive u v := div_pos (mul_pos v.energy_pos v.time_pos) (mul_pos u.energy_pos u.time_pos)
  numerator_change p u := (modal_rescaling p u i).1
  denominator_change p u :=
    (div_mul_cancel₀ (actionUnit u) (mul_pos p.units.energy_pos p.units.time_pos).ne').symm

/-- The index type can be infinite. The allowed set can express an exact vector,
intervals, cross-row correlations, or any predicate on all of the readings. -/
def AgreesRatios {ι : Type*} (rows : ι → Ratio) (allowed : Set (ι → Option ℝ))
    (p : World) : Prop := p.forms ∧ (fun i => (rows i).read p) ∈ allowed

variable {ι : Type*} {rows : ι → Ratio} {allowed : Set (ι → Option ℝ)}

theorem ratios_at_any_units (p : World) (u : Triple) :
    AgreesRatios rows allowed (p.atUnits u) ↔ AgreesRatios rows allowed p := by
  simp only [AgreesRatios, forms_at_units, ratio_invariant]

/-- From any point agreeing with the Forms and the ratio readings, *every* positive unit triple
is reached. The family of readings may be empty, finite or infinite. -/
theorem ratio_partner {p : World} (hp : AgreesRatios rows allowed p) (u : Triple) :
    ∃ q, AgreesRatios rows allowed q ∧ q.units = u ∧
      ∀ i, (rows i).read q = (rows i).read p :=
  ⟨p.atUnits u, (ratios_at_any_units p u).2 hp, rfl, fun i => ratio_invariant (rows i) p u⟩

theorem ratios_force_iff_constant {Y : Type*} {p : World} (hp : AgreesRatios rows allowed p)
    (value : Triple → Y) (y : Y) :
    Forced (AgreesRatios rows allowed) (fun q => value q.units = y) ↔ ∀ u, value u = y := by
  constructor
  · intro h u
    exact h (p.atUnits u) ((ratios_at_any_units p u).2 hp)
  · exact fun h q _ => h q.units

/-- If the observations do fix a changed unit coordinate, some actual observation
accepts the starting point and rejects its rescaling. A pure number cannot do this. -/
theorem fixing_requires_distinguishing_observation {Y : Type*} (obs : Set (World → Prop))
    {p : World} (hp : AgreesRatios rows allowed p) (ho : ∀ row ∈ obs, row p)
    (value : Triple → Y) (u : Triple) (hd : value u ≠ value p.units)
    (h : Forced (fun q => AgreesRatios rows allowed q ∧ ∀ row ∈ obs, row q)
      (fun q => value q.units = value p.units)) :
    ∃ row ∈ obs, row p ∧ ¬ row (p.atUnits u) := by
  by_contra! hn
  exact hd (h (p.atUnits u) ⟨(ratios_at_any_units p u).2 hp, fun row hr => hn row hr (ho row hr)⟩)

/-- Follow a failed conclusion down a well-founded, locally sound derivation.
Every underived input used by the original point is true there. If the conclusion
fixes a scale, at least one *reachable* input distinguishes the rescaled point. -/
theorem dimensional_derivation_has_anchor {X Y : Type*} {R : X → X → Prop} (wf : WellFounded R)
    (claim : X → World → Prop) (root : X) {p : World} (hp : AgreesRatios rows allowed p)
    (leaves : ∀ a, Relation.ReflTransGen R a root → Underived R a → claim a p)
    (step : ∀ b, ¬ Underived R b → ∀ q, AgreesRatios rows allowed q →
      (∀ a, R a b → claim a q) → claim b q)
    (value : Triple → Y) (u : Triple) (different : value u ≠ value p.units)
    (result : ∀ q, AgreesRatios rows allowed q → claim root q → value q.units = value p.units) :
    ∃ a, Relation.ReflTransGen R a root ∧ Underived R a ∧ claim a p ∧ ¬ claim a (p.atUnits u) := by
  let q := p.atUnits u
  have hq : AgreesRatios rows allowed q := (ratios_at_any_units p u).2 hp
  have descent (b : X) : ¬ claim b q →
      ∃ a, Relation.ReflTransGen R a b ∧ Underived R a ∧ ¬ claim a q := by
    induction b using wf.induction with
    | h b ih =>
      intro hb
      by_cases hleaf : Underived R b
      · exact ⟨b, .refl, hleaf, hb⟩
      · have fails : ¬ ∀ a, R a b → claim a q := fun hall => hb (step b hleaf q hq hall)
        push Not at fails
        obtain ⟨a, hab, ha⟩ := fails
        obtain ⟨leaf, path, hleaf, hfalse⟩ := ih a hab ha
        exact ⟨leaf, path.tail hab, hleaf, hfalse⟩
  obtain ⟨a, path, ha, hf⟩ := descent root (fun h => different (result q hq h))
  exact ⟨a, path, ha, leaves a path ha, hf⟩

/-- On the scope premise that every reachable underived input either keeps its truth under
every rescaling of every agreeing point (mathematics, the Forms, ratio readings) or is one of
the observations `obs`, the distinguishing input is an observation whose truth changes under
the rescaling: it carries dimensional information. -/
theorem distinguishing_input_is_observation {X Y : Type*} {R : X → X → Prop}
    (wf : WellFounded R) (claim : X → World → Prop) (root : X) (obs : Set X) {p : World}
    (hp : AgreesRatios rows allowed p)
    (kinds : ∀ a, Relation.ReflTransGen R a root → Underived R a →
      a ∈ obs ∨ ∀ q, AgreesRatios rows allowed q → ∀ v, (claim a (q.atUnits v) ↔ claim a q))
    (leaves : ∀ a, Relation.ReflTransGen R a root → Underived R a → claim a p)
    (step : ∀ b, ¬ Underived R b → ∀ q, AgreesRatios rows allowed q →
      (∀ a, R a b → claim a q) → claim b q)
    (value : Triple → Y) (u : Triple) (different : value u ≠ value p.units)
    (result : ∀ q, AgreesRatios rows allowed q → claim root q → value q.units = value p.units) :
    ∃ a ∈ obs, Relation.ReflTransGen R a root ∧ Underived R a ∧ claim a p ∧
      ¬ claim a (p.atUnits u) := by
  obtain ⟨a, path, leaf, ha, hna⟩ :=
    dimensional_derivation_has_anchor wf claim root hp leaves step value u different result
  rcases kinds a path leaf with hobs | hinv
  · exact ⟨a, hobs, path, leaf, ha, hna⟩
  · exact absurd ((hinv p hp u).mpr ha) hna

/-- Shrink a positive mode action below any proposed bound at fixed radii, speeds and rates.
The action unit moves with it. The statement is about the free Forms. -/
theorem small_action_partner {p : World} (hp : AgreesRatios rows allowed p) (i : Mode)
    (hi : 0 < ‖p.amplitude i‖ ^ 2) {bound : ℝ} (hb : 0 < bound) :
    ∃ q, AgreesRatios rows allowed q ∧ ‖q.amplitude i‖ ^ 2 = bound / 2 ∧
      0 < ‖q.amplitude i‖ ^ 2 ∧ ‖q.amplitude i‖ ^ 2 < bound ∧
      q.radius = p.radius ∧ q.speed = p.speed ∧ q.omega = p.omega := by
  let k := bound / 2 / ‖p.amplitude i‖ ^ 2
  have hk : 0 < k := div_pos (half_pos hb) hi
  let u : Triple := ⟨p.units.length, p.units.time, k * p.units.energy,
    p.units.length_pos, p.units.time_pos, mul_pos hk p.units.energy_pos⟩
  have hs : actionUnit u / actionUnit p.units = k := by
    dsimp [actionUnit, u]
    field_simp [p.units.energy_pos.ne', p.units.time_pos.ne']
  have ha := (modal_rescaling p u i).1
  rw [hs, show k * ‖p.amplitude i‖ ^ 2 = bound / 2 from div_mul_cancel₀ _ hi.ne'] at ha
  refine ⟨p.atUnits u, (ratios_at_any_units p u).2 hp, ha, ha ▸ half_pos hb,
    ha ▸ half_lt_self hb, ?_, ?_, ?_⟩ <;> funext j <;>
    simp [World.atUnits, u, speedUnit, p.units.length_pos.ne', p.units.time_pos.ne']

/-- Every point on MIN-1's full positive d-orbit preserves all ratio readings, at fixed
action and speed. This also gives the separate length/time dilation at fixed speed. -/
theorem fixed_action_speed_orbit {p : World} (hp : AgreesRatios rows allowed p)
    {d : ℝ} (hd : 0 < d) :
    ∃ q, AgreesRatios rows allowed q ∧
      q.units.Agrees (actionUnit p.units) (speedUnit p.units) ∧
      q.units.length = d * p.units.length ∧ q.units.time = d * p.units.time ∧
      q.units.energy = p.units.energy / d ∧
      ∀ i, q.radius i = d * p.radius i ∧ q.speed i = p.speed i ∧
        q.omega i = p.omega i / d ∧ q.amplitude i = p.amplitude i := by
  obtain ⟨u, hu, hL, hT, hE⟩ := Units.scale_orbit p.units
    (show p.units.Agrees (actionUnit p.units) (speedUnit p.units) from ⟨rfl, rfl⟩) hd
  refine ⟨p.atUnits u, (ratios_at_any_units p u).2 hp, hu, hL, hT, hE, fun i => ?_⟩
  have hS : actionUnit u = actionUnit p.units := hu.1
  have hC : speedUnit u = speedUnit p.units := hu.2
  have hSn := (mul_pos p.units.energy_pos p.units.time_pos).ne'
  have hCn := (div_pos p.units.length_pos p.units.time_pos).ne'
  change actionUnit p.units ≠ 0 at hSn
  change speedUnit p.units ≠ 0 at hCn
  simp only [World.atUnits, hL, hT, hS, hC, div_self hSn, div_self hCn, Real.sqrt_one,
    one_smul, one_mul, mul_div_cancel_right₀ _ p.units.length_pos.ne', true_and]
  field_simp [hd.ne', p.units.time_pos.ne']
  simp

/-- A registered channel reads a known positive multiple of one base unit. -/
noncomputable def reading (r : Reading) (f : ℝ) (u : Triple) : Anchor → ℝ
  | .action => actionUnit u
  | .speed => speedUnit u
  | .vibration => f * r.value u

theorem reading_pos (r : Reading) {f : ℝ} (hf : 0 < f) (u : Triple) (a : Anchor) :
    0 < reading r f u a := by
  cases a with
  | action => exact mul_pos u.energy_pos u.time_pos
  | speed => exact div_pos u.length_pos u.time_pos
  | vibration =>
    apply mul_pos hf
    cases r <;> first | exact u.length_pos | exact u.time_pos | exact u.energy_pos

/-- Three possible instrument channels for one and the same indexed mode. -/
noncomputable def vibration (r : Reading) (i : Mode) (p : World) : ℝ :=
  match r with
  | .length => p.radius i
  | .time => 2 * Real.pi / p.omega i
  | .energy => p.omega i * ‖p.amplitude i‖ ^ 2

def Registered (r : Reading) (i : Mode) (f : ℝ) (p : World) : Prop :=
  vibration r i p = f * r.value p.units

theorem vibration_rescaling (r : Reading) (i : Mode) (p : World) (u : Triple) :
    vibration r i (p.atUnits u) = r.value u / r.value p.units * vibration r i p := by
  cases r with
  | length => rfl
  | energy => exact (modal_rescaling p u i).2
  | time =>
    simp only [vibration, Reading.value, World.atUnits]
    by_cases hz : p.omega i = 0
    · simp [hz]
    · field_simp [hz, p.units.time_pos.ne', u.time_pos.ne']

theorem registered_at_units {r : Reading} {i : Mode} {f : ℝ} {p : World}
    (h : Registered r i f p) (u : Triple) : Registered r i f (p.atUnits u) := by
  change vibration r i (p.atUnits u) = f * r.value u
  rw [vibration_rescaling, show vibration r i p = _ from h]
  have hr : 0 < r.value p.units := by
    cases r <;> first | exact p.units.length_pos | exact p.units.time_pos | exact p.units.energy_pos
  field_simp [hr.ne']

/-- Period and energy factors for a pure indexed mode on the common-speed branch.
The action count enters only the energy equality. SIZE-S enters physical spin rulers. -/
theorem indexed_registration {p : World} (i : Mode) (n : ℕ+) (hform : p.forms) (hi : i.domain)
    (hfactor : 0 < i.factor) (hω : 0 < p.omega i) (hL : p.radius i = p.units.length)
    (hc : p.speed i = speedUnit p.units)
    (ha : ‖p.amplitude i‖ ^ 2 = (n : ℝ) * actionUnit p.units) :
    Registered .length i 1 p ∧ Registered .time i (2 * Real.pi / i.factor) p ∧
      Registered .energy i ((n : ℝ) * i.factor) p := by
  obtain ⟨_, hv, _, hd⟩ := hform i hi
  rw [hL] at hd
  obtain ⟨ht, he⟩ := Units.indexed_vibration p.units i n
    (show p.units.Agrees (actionUnit p.units) (speedUnit p.units) from ⟨rfl, rfl⟩)
    hv hω hfactor hd hc
  exact ⟨by simpa [Registered, vibration, Reading.value] using hL, ht,
    by simpa [Registered, vibration, Reading.value, ha, mul_comm (p.omega i)] using he⟩

/-- The evaluation that supplies the prerequisite graph above. -/
theorem calibrated_units (r : Reading) (u : Triple) {s C f y : ℝ}
    (h : u.Agrees s C) (hC : 0 < C) (hf : 0 < f) (hy : y = f * r.value u) :
    u.length = r.size s C f y ∧ u.time = u.length / C ∧ u.energy = s / u.time := by
  refine ⟨Units.reading_inverse r u h hf hy, ?_, (eq_div_iff u.time_pos.ne').2 h.1⟩
  apply (eq_div_iff hC.ne').2
  rw [← h.2]
  field_simp [u.time_pos.ne']

theorem unique_units (r : Reading) {f : ℝ} (hf : 0 < f) (y : Anchor → ℝ)
    (hy : ∀ a, 0 < y a) : ∃! u : Triple, reading r f u = y := by
  have he (u : Triple) : reading r f u = y ↔
      u.Agrees (y .action) (y .speed) ∧ y .vibration = f * r.value u := by
    constructor
    · intro h
      exact ⟨⟨congrFun h .action, congrFun h .speed⟩, (congrFun h .vibration).symm⟩
    · rintro ⟨⟨hs, hC⟩, hv⟩
      funext a
      cases a with
      | action => exact hs
      | speed => exact hC
      | vibration => exact hv.symm
  exact (existsUnique_congr he).mpr (Units.three_anchors r (hy .action) (hy .speed) hf
    (hy .vibration))

/-- Any positive replacement value for the omitted reading is possible with both other
readings, the Forms and the full body of ratio observations held fixed. -/
theorem replace_anchor {good : World → Prop} (closed : ∀ p, good p → ∀ u, good (p.atUnits u))
    (r : Reading) {f : ℝ} (hf : 0 < f) {p : World}
    (hp : good p) (a : Anchor) {z : ℝ} (hz : 0 < z) :
    ∃ q, good q ∧ reading r f q.units a = z ∧
      ∀ b, b ≠ a → reading r f q.units b = reading r f p.units b := by
  let y := Function.update (reading r f p.units) a z
  have hy (b : Anchor) : 0 < y b := by
    by_cases hb : b = a
    · simpa [y, hb] using hz
    · simpa [y, hb] using reading_pos r hf p.units b
  obtain ⟨u, hu, _⟩ := unique_units r hf y hy
  exact ⟨p.atUnits u, closed p hp u, by change reading r f u a = z; simp [hu, y],
    fun b hb => by change reading r f u b = _; simp [hu, y, hb]⟩

def OtherReadings (r : Reading) (f : ℝ) (p : World) (a : Anchor) (q : World) : Prop :=
  ∀ b, b ≠ a → reading r f q.units b = reading r f p.units b

def DifferentAnchor (good : World → Prop) (r : Reading) (f : ℝ) (p : World) (a : Anchor) : Prop :=
  ∃ q, good q ∧ OtherReadings r f p a q ∧ reading r f q.units a ≠ reading r f p.units a

theorem anchor_partner {good : World → Prop} (closed : ∀ p, good p → ∀ u, good (p.atUnits u))
    (r : Reading) {f : ℝ} (hf : 0 < f) {p : World} (hp : good p) (a : Anchor) :
    DifferentAnchor good r f p a := by
  have hpos := reading_pos r hf p.units a
  obtain ⟨q, hq, hnew, hother⟩ := replace_anchor closed r hf hp a
    (mul_pos (by norm_num : (0 : ℝ) < 2) hpos)
  exact ⟨q, hq, hother, by linarith⟩

theorem without_action (r : Reading) {f : ℝ} (hf : 0 < f) {p : World}
    (hp : AgreesRatios rows allowed p) :
    DifferentAnchor (AgreesRatios rows allowed) r f p .action :=
  anchor_partner (fun q h u => (ratios_at_any_units q u).2 h) r hf hp .action

theorem without_speed (r : Reading) {f : ℝ} (hf : 0 < f) {p : World}
    (hp : AgreesRatios rows allowed p) : DifferentAnchor (AgreesRatios rows allowed) r f p .speed :=
  anchor_partner (fun q h u => (ratios_at_any_units q u).2 h) r hf hp .speed

theorem without_vibration (r : Reading) {f : ℝ} (hf : 0 < f) {p : World}
    (hp : AgreesRatios rows allowed p) :
    DifferentAnchor (AgreesRatios rows allowed) r f p .vibration :=
  anchor_partner (fun q h u => (ratios_at_any_units q u).2 h) r hf hp .vibration

/-- Uniqueness is of the unit triple. Different modal preparations can share those units. -/
def Enough (good : World → Prop) (r : Reading) (f : ℝ) : Prop :=
  ∀ y : Anchor → ℝ, (∀ a, 0 < y a) →
    ∃! u : Triple, ∃ p, good p ∧ p.units = u ∧ reading r f u = y

def Needed (good : World → Prop) (r : Reading) (f : ℝ) : Prop :=
  ∀ p, good p → ∀ a, ¬ Forced (fun q => good q ∧ OtherReadings r f p a q)
    (fun q => q.units = p.units)

def Independent (good : World → Prop) (r : Reading) (f : ℝ) : Prop :=
  ∀ p, good p → ∀ a, DifferentAnchor good r f p a

def IsFundamental (good : World → Prop) (r : Reading) (f : ℝ) : Prop :=
  Needed good r f ∧ Enough good r f ∧ Independent good r f

theorem fundamental_of_rescaling {good : World → Prop}
    (closed : ∀ p, good p → ∀ u, good (p.atUnits u)) (r : Reading) {f : ℝ}
    (hf : 0 < f) {p : World} (hp : good p) : IsFundamental good r f := by
  refine ⟨?_, ?_, fun _ hx a => anchor_partner closed r hf hx a⟩
  · intro x hx a forced
    obtain ⟨q, hq, ho, hd⟩ := anchor_partner closed r hf hx a
    exact hd (congrArg (fun u => reading r f u a) (forced q ⟨hq, ho⟩))
  · intro y hy
    obtain ⟨u, hu, huniq⟩ := unique_units r hf y hy
    exact ⟨u, ⟨p.atUnits u, closed p hp u, rfl, hu⟩, fun v ⟨_, _, _, hv⟩ => huniq v hv⟩

theorem three_fundamental (r : Reading) {f : ℝ} (hf : 0 < f) {p : World}
    (hp : AgreesRatios rows allowed p) : IsFundamental (AgreesRatios rows allowed) r f :=
  fundamental_of_rescaling (fun q h u => (ratios_at_any_units q u).2 h) r hf hp

/-- The same necessity, sufficiency and independence with the physical forward channel,
the same mode and its factor retained at *every* partner. -/
theorem registered_three_fundamental (r : Reading) (i : Mode) {f : ℝ} (hf : 0 < f) {p : World}
    (hp : AgreesRatios rows allowed p) (hr : Registered r i f p) :
    IsFundamental (fun q => AgreesRatios rows allowed q ∧ Registered r i f q) r f :=
  fundamental_of_rescaling (fun q h u => ⟨(ratios_at_any_units q u).2 h.1,
    registered_at_units h.2 u⟩) r hf (p := p) ⟨hp, hr⟩

theorem no_ratio_forces_unit (r : Reading) {p : World} (hp : AgreesRatios rows allowed p)
    (y : ℝ) : ¬ Forced (AgreesRatios rows allowed) (fun q => r.value q.units = y) := by
  obtain ⟨q, hq, _, hd⟩ := without_vibration r zero_lt_one hp
  apply partner_precludes_forcing hp (x := p) (value := fun x => r.value x.units) _ y
  exact ⟨q, hq, by simpa [reading] using hd⟩

open Quarks.Core.Evidence in
/-- Move only the log constants. The measured shares, degrees, gaps and owned energies
keep their values. The historical rows and each individual beat rate are dealt with below. -/
def moveLogs (p : Theta) (delta : Const → ℝ) : Theta :=
  { p with c := fun k => p.c k + delta k }

section Ledger

open Quarks.Core.Evidence

theorem move_logs_agrees {d : Data} {p : Theta} (hp : Agrees d p) (delta : Const → ℝ)
    (hk : delta .κQ = 0) (hs : delta .sQ = 0) (hg : delta .G = 0)
    (hbeat : delta .vF = delta .LF) : Agrees d (moveLogs p delta) := by
  have hspace : Obs.spacing (moveLogs p delta) = Obs.spacing p := by
    simp only [Obs.spacing, moveLogs, hbeat]
    ring_nf
  intro row
  cases row with
  | anchor a =>
    change Obs.anchor a (moveLogs p delta) = _
    rw [← hp (.anchor a)]
    cases a <;> simp [anchor_readings, moveLogs, hk, hs, hg]
  | window m =>
    intro lu hlu
    simpa only [hspace] using
      (show 1 ≤ (moveLogs p delta).gap m ∧
        lu.1 ≤ (moveLogs p delta).gap m * Obs.spacing p ∧
        (moveLogs p delta).gap m * Obs.spacing p ≤ lu.2 from hp (.window m) lu hlu)
  | charge w => exact hp (.charge w)
  | spin w => exact hp (.spin w)
  | restEnergy w => exact hp (.restEnergy w)

/-- An explicit electric partner for every common-speed solution. The partner's physical
electric speed is exactly twice C, with the electric indexed rate and C held fixed. -/
theorem double_speed_partner {d : Data} {p : Theta} (hp : Agrees d p) (hc : CommonSpeed p) :
    ∃ q, Agrees d q ∧ q.c .C = p.c .C ∧
      q.c .vQ - q.c .LQ = p.c .vQ - p.c .LQ ∧
      Real.exp (q.c .vQ) = 2 * Real.exp (p.c .C) := by
  let delta : Const → ℝ := fun k => if k = .vQ ∨ k = .LQ then Real.log 2 else 0
  have hq := move_logs_agrees hp delta (by simp [delta]) (by simp [delta])
    (by simp [delta]) (by simp [delta])
  refine ⟨moveLogs p delta, hq, by simp [moveLogs, delta], by simp [moveLogs, delta], ?_⟩
  simp [moveLogs, delta, Real.exp_add, hc.1, mul_comm, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- At *each* prescribed positive physical C, edition 1 admits the common-speed branch
and does not force it, even among solutions sharing this same C. -/
theorem speed_allowed_not_forced {C : ℝ} (hC : 0 < C) :
    (∃ p, Agrees Row.edition1 p ∧ Real.exp (p.c .C) = C ∧ CommonSpeed p) ∧
    ¬ Forced (fun p => Agrees Row.edition1 p ∧ Real.exp (p.c .C) = C) CommonSpeed := by
  obtain ⟨p, hp, hcommon, hc⟩ := SpeedUnit.frozen_allows_C hC
  refine ⟨⟨p, hp, hc, hcommon⟩, ?_⟩
  obtain ⟨q, hq, he, _, hn⟩ := InternalWaveSpeed.speed_not_forced hp hcommon
  exact fun h => hn (h q ⟨hq, he ▸ hc⟩).1

/-- On *every* data set of the ledger's row kinds, at each agreeing common-speed point, the
agreeing points with the same C do not force common internal speed. No row reads v_Q. -/
theorem ledger_cannot_force_speed {d : Data} {p : Theta} (hp : Agrees d p) (hc : CommonSpeed p) :
    ¬ Forced (fun q => Agrees d q ∧ q.c .C = p.c .C) CommonSpeed := by
  obtain ⟨q, hq, he, _, hn⟩ := InternalWaveSpeed.speed_not_forced hp hc
  exact fun h => hn (h q ⟨hq, he⟩).1

end Ledger

open Pilot.P.Constants

/-- All Pilot log constants except the three read by the historical rows. -/
def openKeys : Finset Idx := Finset.univ \ {.κQ, .sQ, .G}

theorem open_keys_count : openKeys.card = 24 := by decide +kernel

/-- Named links to the Pilot's individual proofs, including its joint flavour shift. -/
theorem pilot_partner (k : Idx) (hk : k ∈ openKeys) (v : Obs → ℝ) (b : Con → ℝ)
    (p : Idx → ℝ) (hp : Pilot.Fits.Constants v b p) :
    ∃ q, Pilot.Fits.Constants v b q ∧ q k ≠ p k := by
  cases k with
  | LQ => exact Pilot.Unfixed.Constants.LQ v b p hp
  | vQ => exact Pilot.Unfixed.Constants.vQ v b p hp
  | αQ => exact Pilot.Unfixed.Constants.αQ v b p hp
  | aC => exact Pilot.Unfixed.Constants.aC v b p hp
  | νC => exact Pilot.Unfixed.Constants.νC v b p hp
  | MC => exact Pilot.Unfixed.Constants.MC v b p hp
  | LF => exact Pilot.Unfixed.Constants.LF v b p hp
  | vF => exact Pilot.Unfixed.Constants.vF v b p hp
  | IF => exact Pilot.Unfixed.Constants.IF v b p hp
  | ΩS => exact Pilot.Unfixed.Constants.ΩS v b p hp
  | sS => exact Pilot.Unfixed.Constants.sS v b p hp
  | aI => exact Pilot.Unfixed.Constants.aI v b p hp
  | vI => exact Pilot.Unfixed.Constants.vI v b p hp
  | κI => exact Pilot.Unfixed.Constants.κI v b p hp
  | C => exact Pilot.Unfixed.Constants.C v b p hp
  | aG => exact Pilot.Unfixed.Constants.aG v b p hp
  | vG => exact Pilot.Unfixed.Constants.vG v b p hp
  | κG => exact Pilot.Unfixed.Constants.κG v b p hp
  | lamG => exact Pilot.Unfixed.Constants.lamG v b p hp
  | RE => exact Pilot.Unfixed.Constants.RE v b p hp
  | cE => exact Pilot.Unfixed.Constants.cE v b p hp
  | κE => exact Pilot.Unfixed.Constants.κE v b p hp
  | g => exact Pilot.Unfixed.Constants.g v b p hp
  | η => exact Pilot.Unfixed.Constants.η v b p hp
  | κQ | sQ | G => simp [openKeys] at hk

theorem pilot_not_forced (k : Idx) (hk : k ∈ openKeys) (v : Obs → ℝ) (b : Con → ℝ) (z : ℝ) :
    ¬ Forced (Pilot.Fits.Constants v b) (fun p => p k = z) := by
  obtain ⟨p, hp⟩ := Pilot.P.Constants.nonempty v b
  exact partner_precludes_forcing hp (pilot_partner k hk v b p hp) z

abbrev FrozenKey := Quarks.Core.Evidence.Const

def frozenKey : Idx → FrozenKey
  | .LQ => .LQ
  | .vQ => .vQ
  | .αQ => .αQ
  | .κQ => .κQ
  | .sQ => .sQ
  | .aC => .aC
  | .νC => .νC
  | .MC => .MC
  | .LF => .LF
  | .vF => .vF
  | .IF => .IF
  | .ΩS => .ΩS
  | .sS => .sS
  | .aI => .aI
  | .vI => .vI
  | .κI => .κI
  | .C => .C
  | .aG => .aG
  | .vG => .vG
  | .κG => .κG
  | .lamG => .lamG
  | .G => .G
  | .RE => .RE
  | .cE => .cE
  | .κE => .κE
  | .g => .g
  | .η => .η

private def beatBlock : FrozenKey → FrozenKey
  | .vF => .LF
  | k => k

/-- A partner on the full ledger, including its four separate windows, for each of the
same 24 constants. The shift can give the selected log constant *any* prescribed value. -/
theorem frozen_replace_constant (k : Idx) (hk : k ∈ openKeys) {d : Quarks.Core.Evidence.Data}
    {p : Quarks.Core.Evidence.Theta} (hp : Quarks.Core.Evidence.Agrees d p) (z : ℝ) :
    ∃ q, Quarks.Core.Evidence.Agrees d q ∧ q.c (frozenKey k) = z := by
  let key := beatBlock (frozenKey k)
  let delta (j : FrozenKey) := if beatBlock j = key then z - p.c (frozenKey k) else 0
  have hsafe : (.κQ : FrozenKey) ≠ key ∧ (.sQ : FrozenKey) ≠ key ∧ (.G : FrozenKey) ≠ key := by
    cases k <;> simp_all [key, frozenKey, beatBlock, openKeys]
  refine ⟨moveLogs p delta, move_logs_agrees hp delta ?_ ?_ ?_ rfl, ?_⟩
  · simp [delta, beatBlock, hsafe.1]
  · simp [delta, beatBlock, hsafe.2.1]
  · simp [delta, beatBlock, hsafe.2.2]
  · simp [moveLogs, delta, key]

/-- Exponentiating the freely varying log coordinate gives distinct positive physical values. -/
theorem frozen_constant_not_forced (k : Idx) (hk : k ∈ openKeys) (z : ℝ) :
    ¬ Forced (Quarks.Core.Evidence.Agrees Quarks.Core.Evidence.Row.edition1)
      (fun p => Real.exp (p.c (frozenKey k)) = z) := by
  have hp := (seed_agrees 0).1
  obtain ⟨q, hq, he⟩ := frozen_replace_constant k hk hp ((seed 0).c (frozenKey k) + 1)
  apply partner_precludes_forcing hp (value := fun p => Real.exp (p.c (frozenKey k))) _ z
  exact ⟨q, hq, fun h => by have := Real.exp_injective h; linarith⟩

/-- The same on *every* data set of the ledger's row kinds that has an agreeing point. -/
theorem ledger_cannot_force_constant (k : Idx) (hk : k ∈ openKeys)
    {d : Quarks.Core.Evidence.Data} {p : Quarks.Core.Evidence.Theta}
    (hp : Quarks.Core.Evidence.Agrees d p) (z : ℝ) :
    ¬ Forced (Quarks.Core.Evidence.Agrees d) (fun q => Real.exp (q.c (frozenKey k)) = z) := by
  obtain ⟨q, hq, he⟩ := frozen_replace_constant k hk hp (p.c (frozenKey k) + 1)
  apply partner_precludes_forcing hp (value := fun x => Real.exp (x.c (frozenKey k))) _ z
  exact ⟨q, hq, fun h => by have := Real.exp_injective h; linarith⟩

/-- The Pilot logarithmic constant and the corresponding positive physical constant
on the full frozen ledger. Both data domains have explicit existence proofs. -/
def OnFileUnforced (k : Idx) : Prop :=
  (∀ v b z, ¬ Forced (Pilot.Fits.Constants v b) (fun p => p k = z)) ∧
  (∀ z, ¬ Forced (Quarks.Core.Evidence.Agrees Quarks.Core.Evidence.Row.edition1)
    (fun p => Real.exp (p.c (frozenKey k)) = z))

theorem onFile_unforced (k : Idx) (hk : k ∈ openKeys) : OnFileUnforced k :=
  ⟨pilot_not_forced k hk, frozen_constant_not_forced k hk⟩

namespace NotForced

theorem LQ : OnFileUnforced .LQ := onFile_unforced _ (by decide)
theorem vQ : OnFileUnforced .vQ := onFile_unforced _ (by decide)
theorem αQ : OnFileUnforced .αQ := onFile_unforced _ (by decide)
theorem aC : OnFileUnforced .aC := onFile_unforced _ (by decide)
theorem νC : OnFileUnforced .νC := onFile_unforced _ (by decide)
theorem MC : OnFileUnforced .MC := onFile_unforced _ (by decide)
theorem LF : OnFileUnforced .LF := onFile_unforced _ (by decide)
theorem vF : OnFileUnforced .vF := onFile_unforced _ (by decide)
theorem IF : OnFileUnforced .IF := onFile_unforced _ (by decide)
theorem ΩS : OnFileUnforced .ΩS := onFile_unforced _ (by decide)
theorem sS : OnFileUnforced .sS := onFile_unforced _ (by decide)
theorem aI : OnFileUnforced .aI := onFile_unforced _ (by decide)
theorem vI : OnFileUnforced .vI := onFile_unforced _ (by decide)
theorem κI : OnFileUnforced .κI := onFile_unforced _ (by decide)
theorem C : OnFileUnforced .C := onFile_unforced _ (by decide)
theorem aG : OnFileUnforced .aG := onFile_unforced _ (by decide)
theorem vG : OnFileUnforced .vG := onFile_unforced _ (by decide)
theorem κG : OnFileUnforced .κG := onFile_unforced _ (by decide)
theorem lamG : OnFileUnforced .lamG := onFile_unforced _ (by decide)
theorem RE : OnFileUnforced .RE := onFile_unforced _ (by decide)
theorem cE : OnFileUnforced .cE := onFile_unforced _ (by decide)
theorem κE : OnFileUnforced .κE := onFile_unforced _ (by decide)
theorem g : OnFileUnforced .g := onFile_unforced _ (by decide)
theorem η : OnFileUnforced .η := onFile_unforced _ (by decide)

end NotForced

/-- The three historical readings and the proposed T506–T512 readings force the
entire vector at every point reproducing them. The readings are explicit hypotheses. -/
theorem candidates_force_constants (p : Idx → ℝ) (v w : Obs → ℝ)
    (hv : Pilot.Leaf.P5.H_onFile p v) (hw : Pilot.Leaf.P5.O_candidates p w) :
    Forced (fun q => Pilot.Leaf.P5.H_onFile q v ∧ Pilot.Leaf.P5.O_candidates q w)
      (fun q => q = p) :=
  fun q hq => Pilot.Split.P5.constants q p v w hq.1 hv hq.2 hw

end MinimumScale.Fundamental
