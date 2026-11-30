import CollapseFromObservation.DomainReadings
import CollapseFromObservation.TripsFibreData

/-!
# Trip ownership in the photon experiment

HINT, msg_714, 28 November 2026, I-03, “The author’s setup”:
"Yes, and remember that our premise that it collapses everywhere at once and separately in each internal dimension"

The calculation concerns supported endpoints at the common time, with a map on each participating
space and correlations between outcomes. It takes the agreed `work/I-03.md` (28 November 2026) as
an explicit input, with its two claims at full strength, as the plan's event-input binding gives
them:

I03-TIME. The complete CE point-apparatus update is conditionally constructed on COL-P08–P16,
C-LIFT, C-DOMAIN and the CE preparation. What I-03 derives, at full strength: no jump that changes
an energy or momentum reading occurs alone; on every closed account it is paired at its own T with
compensating jumps of opposite total, wherever these are, unless a continuous exchange carries it.
So a changing part of the correlated configuration with no other store at its own place and no
continuous exchange changes at the same T as a compensating store elsewhere. The necessity of one
T_* for the entire correlated configuration is stopped at [equation (T) admits balanced
intermediate physical-store readings and assigns no time to changes invisible to those readings].
The stop rests on (T), from RP’s laws (IMPORT), and on CE’s stores and branch update (C-APP,
C-END, UNTRACED); by rule 7 it decides nothing against the author’s setup.

I03-SPACE. Separately typed maps with one permitted correlated outcome are conditionally
constructed on GEO-E06, LT-P04–P09, FC57 and COL-P17 on their CE/DY domains, with the further
initiating premises where used. Equation (S) fixes an equal-total locus. The sector-initiated
support and component maps require further construction. Necessity from conservation is stopped
at [equation (S) fixes a set of equal-total endpoints and does not supply the sector-initiated
support or any component event map]; by rule 7 the stop decides nothing against the author’s
setup.

The OP-02 input and both domains are also given in DOMAIN.md.

The index of a photon tag is distinct from an internal-space index. The ownership hypotheses below
state which object has the tested return. All actions in this calculation are on GT's tested turn.
-/

open Finset

namespace CollapseFromObservation.Domain

open Trips

variable {k n m : ℕ}

/-- PART-OWNS-TRIP (UNTRACED). Each occupied tagged part occurs as the whole wave of the
observed space in the tested domain, with its own action in that coordinate. No closing is
assumed by this relation. Other entries of its witness are unrestricted. -/
def PartOwnsTrip (tested : (Fin n → ℂ) → (Fin 7 → ℂ) → Prop) (a : Fin 7) (s : ℝ)
    (b : Fin k → Fin n → ℂ) : Prop :=
  ∀ l, b l ≠ 0 → ∃ u, tested (b l) u ∧ u a = turnFactor (action (b l) / s)

/-- The observed-coordinate condition that D-SPACE places on these occupied parts. -/
def TaggedSpacePass (s : ℝ) (b : Fin k → Fin n → ℂ) : Prop :=
  ∀ l, b l ≠ 0 → WholeTurn s (action (b l))

theorem tagged_pass_of_dSpace {tested : (Fin n → ℂ) → (Fin 7 → ℂ) → Prop} {a : Fin 7} {s : ℝ}
    {b : Fin k → Fin n → ℂ} (domain : PartOwnsTrip tested a s b)
    (hspace : ∀ x u, tested x u → DSpace u) : TaggedSpacePass s b := by
  intro l hl
  obtain ⟨u, htested, hreturn⟩ := domain l hl
  exact (turnFactor_div_eq_one_iff _ _).mp (hreturn.symm.trans (hspace (b l) u htested a))

/-- Construct ORTH-TRIPS with the occupied parts themselves as its orthogonal witnesses. -/
theorem orthTrips_of_tagged_pass {s : ℝ} {b : Fin k → Fin n → ℂ} {φ : Fin k → Fin m → ℂ}
    (htags : TagsOrthonormal φ) (hparts : PartsOrthogonal b) (h : TaggedSpacePass s b) :
    OrthTrips s (occ (joint b φ)) := by
  obtain ⟨r, e, hinj, hne, hsum⟩ := exists_nonzero_enum b
  refine ⟨r, fun t => b (e t), ?_, fun i j hij => hparts _ _ (fun he => hij (hinj he)),
    fun t => ⟨hne t, (survivesOwnTrips_iff (hne t)).mpr (h (e t) (hne t))⟩⟩
  funext i j
  rw [occ_joint_orthonormal b htags, hsum]

/-- The implications use TRIP-1's orthogonal equivalence. Ordinary FIBRE-DATA follows. -/
theorem dSpace_collapse_chain {tested : (Fin n → ℂ) → (Fin 7 → ℂ) → Prop} {a : Fin 7} {s : ℝ} (hs : 0 < s)
    {b : Fin k → Fin n → ℂ} {φ : Fin k → Fin m → ℂ}
    (domain : PartOwnsTrip tested a s b) (hspace : ∀ x u, tested x u → DSpace u)
    (htags : TagsOrthonormal φ) (hparts : PartsOrthogonal b) :
    OrthTrips s (occ (joint b φ)) ∧ WholesAreParts s b ∧ FibreData s (occ (joint b φ)) := by
  have hort := orthTrips_of_tagged_pass htags hparts (tagged_pass_of_dSpace domain hspace)
  have horthData := (orthTrips_iff_fibreDataOrth _).mp hort
  have hw := (fibreDataOrth_iff_wholesAreParts hs htags hparts).mp horthData
  exact ⟨hort, hw, fibreData_of_wholesAreParts hs htags hw⟩

theorem dSpace_one_unit {tested : (Fin n → ℂ) → (Fin 7 → ℂ) → Prop} {a : Fin 7} {s : ℝ} (hs : 0 < s)
    {b : Fin k → Fin n → ℂ} {φ : Fin k → Fin m → ℂ}
    (domain : PartOwnsTrip tested a s b) (hspace : ∀ x u, tested x u → DSpace u)
    (htags : TagsOrthonormal φ) (hparts : PartsOrthogonal b) (htot : ∑ l, action (b l) = s) :
    ∃ j, action (b j) = s ∧ ∀ l, l ≠ j → b l = 0 :=
  orthTrips_one_unit_placement hs htags hparts htot
    (dSpace_collapse_chain hs domain hspace htags hparts).1

/-- The converse for the same occupied-coordinate test. -/
theorem tagged_pass_iff_orthTrips {s : ℝ} (hs : 0 < s) {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (htags : TagsOrthonormal φ) (hparts : PartsOrthogonal b) :
    TaggedSpacePass s b ↔ OrthTrips s (occ (joint b φ)) := by
  refine ⟨orthTrips_of_tagged_pass htags hparts, fun h l _ => ?_⟩
  have hw := (fibreDataOrth_iff_wholesAreParts hs htags hparts).mp
    ((orthTrips_iff_fibreDataOrth _).mp h)
  exact (wholeTurn_iff_nat hs (action_nonneg _)).mpr (hw l)

/-- The converse of `tagged_pass_of_dSpace`: some tested domain in which the occupied parts own
their trips (PART-OWNS-TRIP) and D-SPACE holds exists exactly when every occupied part makes a
whole turn. Ownership names which waves are tested; D-SPACE supplies the whole units. -/
theorem partOwns_dSpace_iff_taggedPass (a : Fin 7) (s : ℝ) (b : Fin k → Fin n → ℂ) :
    (∃ tested : (Fin n → ℂ) → (Fin 7 → ℂ) → Prop,
        PartOwnsTrip tested a s b ∧ ∀ x u, tested x u → DSpace u) ↔ TaggedSpacePass s b := by
  constructor
  · rintro ⟨tested, h1, h2⟩
    exact tagged_pass_of_dSpace h1 h2
  · intro h
    refine ⟨fun x u => (∃ l, b l ≠ 0 ∧ x = b l) ∧ u = fun _ => 1, ?_, ?_⟩
    · intro l hl
      refine ⟨fun _ => 1, ⟨⟨l, hl, rfl⟩, rfl⟩, ?_⟩
      exact ((turnFactor_div_eq_one_iff _ _).mpr (h l hl)).symm
    · rintro x u ⟨_, rfl⟩ i
      rfl

/-- For orthonormal tags and orthogonal parts, ORTH-TRIPS splits exactly into PART-OWNS-TRIP
(which waves own their trips) and D-SPACE (the test those waves meet). -/
theorem partOwns_dSpace_iff_orthTrips {s : ℝ} (hs : 0 < s) (a : Fin 7) {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (htags : TagsOrthonormal φ) (hparts : PartsOrthogonal b) :
    (∃ tested : (Fin n → ℂ) → (Fin 7 → ℂ) → Prop,
        PartOwnsTrip tested a s b ∧ ∀ x u, tested x u → DSpace u) ↔
      OrthTrips s (occ (joint b φ)) :=
  (partOwns_dSpace_iff_taggedPass a s b).trans (tagged_pass_iff_orthTrips hs htags hparts)

/-- The terminal action vector for a unit at bin j. -/
def spot (s : ℝ) (j : Fin k) (i : Fin k) : ℝ := if i = j then s else 0

theorem spot_mem {s : ℝ} (hs : 0 < s) (j : Fin k) : spot s j ∈ ShareSet k s := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold spot
    split <;> linarith
  · simp [spot]

theorem tagged_placements_iff {s : ℝ} (hs : 0 < s) {p : Fin k → ℝ} (hp : p ∈ ShareSet k s) :
    TaggedSpacePass s (partsOf p) ↔ ∃ j, p = spot s j :=
  (tagged_pass_iff_orthTrips hs (stdTags_orthonormal k) (partsOf_orthogonal p)).trans
    (observation_orthTrips_iff_placement hs hp).2

/-- The cardinality is that of the actual set passing the test, including k = 0. -/
theorem tagged_placement_count {s : ℝ} (hs : 0 < s) (k : ℕ) :
    {p : Fin k → ℝ | p ∈ ShareSet k s ∧ TaggedSpacePass s (partsOf p)}.ncard = k := by
  classical
  have hset : {p : Fin k → ℝ | p ∈ ShareSet k s ∧ TaggedSpacePass s (partsOf p)} =
      Set.range (spot (k := k) s) := by
    ext p
    constructor
    · rintro ⟨hp, ht⟩
      obtain ⟨j, hj⟩ := (tagged_placements_iff hs hp).mp ht
      exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨spot_mem hs j, (tagged_placements_iff hs (spot_mem hs j)).mpr ⟨j, rfl⟩⟩
  have hinj : Function.Injective (spot (k := k) s) := by
    intro i j hij
    by_contra h
    have he := congrFun hij i
    simp [spot, h, hs.ne'] at he
  rw [hset, Set.ncard_range_of_injective hinj]
  simp

/-- PHOTON-JOINT-RETURN (UNTRACED). The trip for this photon-correlated preparation has
the multiplier of TRIP-1's joint action on its tested fibre. -/
def PhotonJointReturn (s : ℝ) (b : Fin k → Fin n → ℂ) (φ : Fin k → Fin m → ℂ)
    (whole : ℂ) : Prop := whole = turnFactor (jaction (joint b φ) / s)

theorem dJoint_photon_iff {s : ℝ} {b : Fin k → Fin n → ℂ} {φ : Fin k → Fin m → ℂ}
    {whole : ℂ} (hr : PhotonJointReturn s b φ whole) :
    DJoint whole ↔ SurvivesJointTrips s b φ := by
  unfold DJoint
  rw [hr]
  exact turnFactor_div_eq_one_iff _ _

/-- Every nonnegative split of one unit has the same joint trip result. -/
theorem dJoint_all_shares {s : ℝ} (hs : 0 < s) {p : Fin k → ℝ} (hp : p ∈ ShareSet k s)
    {whole : ℂ} (hr : PhotonJointReturn s (partsOf p) (stdTags k) whole) : DJoint whole := by
  apply (dJoint_photon_iff hr).mpr
  unfold SurvivesJointTrips
  rw [jaction_joint_orthonormal _ (stdTags_orthonormal k), action_sum_partsOf hp]
  exact (wholeTurn_iff hs.ne').mpr ⟨1, by simp⟩

/-- CE's two shares in its worked preparation, in units s = 1. -/
noncomputable def ceShares : Fin 2 → ℝ := ![3/4, 1/4]

theorem ce_mem : ceShares ∈ ShareSet 2 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [ceShares]
  · norm_num [ceShares, Fin.sum_univ_two]

theorem ce_no_full_bin (i : Fin 2) : ceShares i ≠ 1 := by
  fin_cases i <;> norm_num [ceShares]

/-- The witness names CE's actual shares. FIBRE-DATA already fails for these tags. -/
theorem ce_joint_split {whole : ℂ}
    (hr : PhotonJointReturn 1 (partsOf ceShares) (stdTags 2) whole) :
    (∀ i, action (partsOf ceShares i) = ceShares i) ∧ DJoint whole ∧
    ¬ FibreData 1 (occ (joint (partsOf ceShares) (stdTags 2))) ∧
    ¬ OrthTrips 1 (occ (joint (partsOf ceShares) (stdTags 2))) ∧
    ¬ WholesAreParts 1 (partsOf ceShares) := by
  have hfail : ¬ FibreData 1 (occ (joint (partsOf ceShares) (stdTags 2))) := by
    intro h
    obtain ⟨j, hj⟩ := (observation_admissible_iff_placement one_pos ce_mem).2.mp h
    exact ce_no_full_bin j (by simpa using congrFun hj j)
  exact ⟨action_partsOf ce_mem.1, dJoint_all_shares one_pos ce_mem hr, hfail,
    fun h => hfail (fibreDataOrth_imp_fibreData ((orthTrips_iff_fibreDataOrth _).mp h)),
    fun h => hfail (fibreData_of_wholesAreParts one_pos (stdTags_orthonormal 2) h)⟩

end CollapseFromObservation.Domain
