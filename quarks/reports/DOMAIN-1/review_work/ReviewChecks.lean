import CollapseFromObservation.DomainObservation

/-! DOMAIN-1 review: the reviewer's own checks (scratch, not part of the library). -/

open CollapseFromObservation CollapseFromObservation.Domain CollapseFromObservation.Trips

namespace ReviewDomain1

variable {k n m : ℕ}

/-- The converse of `tagged_pass_of_dSpace`. PART-OWNS-TRIP together with D-SPACE on the tested
profiles is equivalent to the occupied-coordinate test itself. -/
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

/-- Hence, for orthonormal tags and orthogonal parts, the premise of the D-SPACE branch of Part 5
(PART-OWNS-TRIP with D-SPACE) is equivalent to ORTH-TRIPS, the first link of its conclusion. -/
theorem partOwns_dSpace_iff_orthTrips {s : ℝ} (hs : 0 < s) (a : Fin 7) {b : Fin k → Fin n → ℂ}
    {φ : Fin k → Fin m → ℂ} (htags : TagsOrthonormal φ) (hparts : PartsOrthogonal b) :
    (∃ tested : (Fin n → ℂ) → (Fin 7 → ℂ) → Prop,
        PartOwnsTrip tested a s b ∧ ∀ x u, tested x u → DSpace u) ↔
      OrthTrips s (occ (joint b φ)) :=
  (partOwns_dSpace_iff_taggedPass a s b).trans (tagged_pass_iff_orthTrips hs htags hparts)

/-- D-SPACE on every tested profile, without part ownership, leaves CE's split in place: on the
direct readout no bin registers. So D-SPACE alone, like D-JOINT alone, does not give one click. -/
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

/-- The direct delivery of the incoming parts to the bins is the identity transfer. It satisfies
DETECTOR-TRANSFER's integrality at an incoming one-unit vector exactly when that vector is a
one-place vector. -/
theorem identity_transfer_iff_placement {s : ℝ} (hs : 0 < s) {p : Fin k → ℝ}
    (hp : p ∈ ShareSet k s) :
    (∀ i, WholeTurn s (p i)) ↔ ∃ j, p = spot s j := by
  have hr : ReadsLocalUnit s p (fun i => p i = s) := fun _ => Iff.rfl
  rw [terminal_units_iff_one_click hs hp hr, one_click_iff_placement hs hp hr]

end ReviewDomain1

#print axioms ReviewDomain1.partOwns_dSpace_iff_taggedPass
#print axioms ReviewDomain1.partOwns_dSpace_iff_orthTrips
#print axioms ReviewDomain1.dSpace_without_ownership_no_click
#print axioms ReviewDomain1.identity_transfer_iff_placement
