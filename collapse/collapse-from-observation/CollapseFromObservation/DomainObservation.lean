import CollapseFromObservation.DomainCollapse

/-!
# What a single localized detection constrains

HINT, msg_714, 28 November 2026, I-03, “The author’s setup”:
"Yes, and remember that our premise that it collapses everywhere at once and separately in each internal dimension"

I03-TIME (CE's common-time point laboratory) and I03-SPACE (DY's component maps and CE's
spin–top endpoint) enter at the end states specified in DomainCollapse and DOMAIN.md. We compare
one resolved detection with the terminal actions of one unit. AP1 A08 reports a position-sensitive
electron-counting system that recorded the buildup of an interference pattern with a series of
incoming single electrons. A09 reports a strong anticorrelation between the triggered detections
on both sides of a beam splitter, and interference with the same source. Those observations
concern detector output. The relation of a detector bin to a local action is an explicit
hypothesis (LOCAL-UNIT-READOUT), and so is the delivery of each incoming part unchanged to its bin
(DIRECT-DELIVERY, the identity transfer). Every theorem below concerns event support.
-/

open Finset

namespace CollapseFromObservation.Domain

variable {k n m : ℕ}

/-- LOCAL-UNIT-READOUT (UNTRACED). A resolved bin registers exactly when the terminal
action received there is s. This allows any number of bins to register. -/
def ReadsLocalUnit (s : ℝ) (q : Fin k → ℝ) (click : Fin k → Prop) : Prop :=
  ∀ i, click i ↔ q i = s

/-- With a positive unit and a nonnegative closed terminal account, one registered place
is equivalent to a one-place terminal action vector. -/
theorem one_click_iff_placement {s : ℝ} (hs : 0 < s) {q : Fin k → ℝ} (hq : q ∈ ShareSet k s)
    {click : Fin k → Prop} (readout : ReadsLocalUnit s q click) :
    (∃! i, click i) ↔ ∃ j, q = spot s j := by
  constructor
  · rintro ⟨j, hj, _⟩
    have hjfull := (readout j).mp hj
    have hsum := Finset.add_sum_erase univ q (mem_univ j)
    rw [hq.2, hjfull] at hsum
    have hz : ∑ i ∈ univ.erase j, q i = 0 := by linarith
    have hempty := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq.1 i)).mp hz
    refine ⟨j, funext fun i => ?_⟩
    by_cases hij : i = j
    · subst i
      simpa [spot] using hjfull
    · simpa [spot, hij] using hempty i (mem_erase.mpr ⟨hij, mem_univ i⟩)
  · rintro ⟨j, rfl⟩
    refine ⟨j, (readout j).mpr (by simp [spot]), fun i hi => ?_⟩
    by_contra hij
    have hf := (readout i).mp hi
    simp [spot, hij, hs.ne] at hf

/-- D-SPACE in the actual part domain implies one click on the direct part readout.
The readout of the part actions themselves is DIRECT-DELIVERY (UNTRACED): each part
reaches its bin unchanged. -/
theorem dSpace_one_click {tested : (Fin n → ℂ) → (Fin 7 → ℂ) → Prop} {a : Fin 7} {s : ℝ} (hs : 0 < s)
    {b : Fin k → Fin n → ℂ} {φ : Fin k → Fin m → ℂ}
    (domain : PartOwnsTrip tested a s b) (hspace : ∀ x u, tested x u → DSpace u)
    (htags : TagsOrthonormal φ) (hparts : PartsOrthogonal b) (htot : ∑ l, action (b l) = s)
    {click : Fin k → Prop} (readout : ReadsLocalUnit s (fun l => action (b l)) click) :
    ∃! i, click i := by
  apply (one_click_iff_placement hs ⟨fun l => action_nonneg (b l), htot⟩ readout).mpr
  obtain ⟨j, hj, hrest⟩ := dSpace_one_unit hs domain hspace htags hparts htot
  refine ⟨j, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst i
    simpa [spot] using hj
  · simp [spot, hij, hrest i hij, action]

/-- Direct readout of CE's unchanged fractional terminal actions gives zero full-unit bins. The
unchanged delivery is DIRECT-DELIVERY (UNTRACED). -/
theorem ce_direct_readout {whole : ℂ} (hr : PhotonJointReturn 1 (partsOf ceShares) (stdTags 2) whole)
    {click : Fin 2 → Prop} (readout : ReadsLocalUnit 1 ceShares click) :
    DJoint whole ∧ ∀ i, ¬ click i :=
  ⟨dJoint_all_shares one_pos ce_mem hr, fun i hi => ce_no_full_bin i ((readout i).mp hi)⟩

/-- D-SPACE restricts only the returns of the tested waves. If no photon-separated part is itself
a tested whole (the parts own no repeats), D-SPACE holds on every tested profile, PART-OWNS-TRIP
fails, and the direct readout of CE's split has no single click, as under D-JOINT. -/
theorem dSpace_without_ownership_no_click :
    ∃ tested : (Fin 2 → ℂ) → (Fin 7 → ℂ) → Prop, (∀ x u, tested x u → DSpace u) ∧
      ¬ PartOwnsTrip tested 0 1 (partsOf ceShares) ∧
      ∀ click : Fin 2 → Prop, ReadsLocalUnit 1 ceShares click → ¬ ∃! i, click i := by
  refine ⟨fun _ _ => False, fun _ _ h => h.elim, ?_, ?_⟩
  · intro h
    have hne : partsOf ceShares 0 ≠ 0 := by
      intro h0
      have h1 := congrArg action h0
      rw [action_partsOf ce_mem.1] at h1
      have h2 : action (0 : Fin 2 → ℂ) = 0 := by simp [action]
      rw [h2] at h1
      norm_num [ceShares] at h1
    obtain ⟨u, hu, _⟩ := h 0 hne
    exact hu
  · rintro click hr ⟨i, hi, _⟩
    exact ce_no_full_bin i ((hr i).mp hi)

/-- DETECTOR-TRANSFER (UNTRACED). For an actual supported transfer from the incoming p,
the receiving bins keep the total and each receives a whole number of local units.
The relation distinguishes the incoming split from the terminal response. -/
def DetectorTransfer (s : ℝ) (transfer : (Fin k → ℝ) → (Fin k → ℝ) → Prop) : Prop :=
  ∀ p ∈ ShareSet k s, ∀ q, transfer p q → q ∈ ShareSet k s ∧ ∀ i, WholeTurn s (q i)

/-- Exact strength of terminal integrality for the direct one-unit readout. -/
theorem terminal_units_iff_one_click {s : ℝ} (hs : 0 < s) {q : Fin k → ℝ} (hq : q ∈ ShareSet k s)
    {click : Fin k → Prop} (readout : ReadsLocalUnit s q click) :
    (∀ i, WholeTurn s (q i)) ↔ ∃! i, click i := by
  rw [one_click_iff_placement hs hq readout]
  constructor
  · intro hall
    apply wholeUnitVectors_one hs
    exact ⟨fun i => (wholeTurn_iff_nat hs (hq.1 i)).mp (hall i), by simpa using hq.2⟩
  · rintro ⟨j, rfl⟩ i
    apply (wholeTurn_iff hs.ne').mpr
    by_cases hij : i = j
    · exact ⟨1, by simp [spot, hij]⟩
    · exact ⟨0, by simp [spot, hij]⟩

/-- DIRECT-DELIVERY is the identity transfer `q = p`. It meets DETECTOR-TRANSFER's integrality at
an incoming one-unit vector exactly when that vector is already a one-place vector. -/
theorem identity_transfer_iff_placement {s : ℝ} (hs : 0 < s) {p : Fin k → ℝ}
    (hp : p ∈ ShareSet k s) :
    (∀ i, WholeTurn s (p i)) ↔ ∃ j, p = spot s j := by
  have hr : ReadsLocalUnit s p (fun i => p i = s) := fun _ => Iff.rfl
  rw [terminal_units_iff_one_click hs hp hr, one_click_iff_placement hs hp hr]

/-- One joint incoming wave can retain its fractional split and give one localized detector
outcome on the named transfer premise. -/
theorem dJoint_transfer_one_click {s : ℝ} (hs : 0 < s) {p q : Fin k → ℝ}
    (hp : p ∈ ShareSet k s) {whole : ℂ} (hr : PhotonJointReturn s (partsOf p) (stdTags k) whole)
    {transfer : (Fin k → ℝ) → (Fin k → ℝ) → Prop} (hdet : DetectorTransfer s transfer)
    (htransfer : transfer p q) {click : Fin k → Prop} (readout : ReadsLocalUnit s q click) :
    DJoint whole ∧ ∃! i, click i := by
  obtain ⟨hq, hw⟩ := hdet p hp q htransfer
  exact ⟨dJoint_all_shares hs hp hr, (terminal_units_iff_one_click hs hq readout).mp hw⟩

/-- A nonempty mathematical response relation: for any chosen occupied input bin the output can
be a whole unit there. Both occupied bins of CE are allowed. This states support only. -/
theorem supported_transfer_example {s : ℝ} (hs : 0 < s) :
    DetectorTransfer (k := k) s (fun p q => ∃ j, 0 < p j ∧ q = spot s j) ∧
    ∀ (p : Fin k → ℝ) (j : Fin k), 0 < p j →
      ∃ q : Fin k → ℝ, (∃ i, 0 < p i ∧ q = spot s i) ∧ ReadsLocalUnit s q (· = j) := by
  constructor
  · rintro p _ q ⟨j, _, rfl⟩
    refine ⟨spot_mem hs j, fun i => (wholeTurn_iff hs.ne').mpr ?_⟩
    by_cases hij : i = j
    · exact ⟨1, by simp [spot, hij]⟩
    · exact ⟨0, by simp [spot, hij]⟩
  · intro p j hj
    refine ⟨spot s j, ⟨j, hj, rfl⟩, fun i => ?_⟩
    by_cases hij : i = j <;> simp [spot, hij, hs.ne', hs.ne]

end CollapseFromObservation.Domain
