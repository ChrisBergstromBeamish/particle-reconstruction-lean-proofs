import CollapseFromObservation.Basic

set_option linter.style.header false

/-!
# Part 2, complete parts: N whole units among k parts

The hypothesis, step 3 and 4 (msg_846): "The Granularity lets a complete wave carry only whole
units, and conservation fixes the total. ... N whole units among k parts have only a countable set
of placements; with one unit, all of it lands in one part."

**The mathematics.** A placement of `N` whole units among `k` parts is a vector of natural numbers
`n : Fin k → ℕ` with `∑ n = N` (Mathlib's `Finset.Nat.antidiagonalTuple k N`). There are exactly
`C(N + k - 1, k - 1)` of them (stars and bars, through `Sym (Fin k) N`). For `N = 1` they are
exactly the `k` vectors with the whole unit in one part.

**The form that Part 3 feeds.** If every part's action is a whole multiple `n_j s` of the unit
`s > 0` and the actions sum to `N s`, then the vector of whole numbers is one of these placements,
and the admissible action vectors are exactly the images `j ↦ n_j s` of the placements, as many as
the placements. Premises: none (the whole-unit hypothesis is the input that Part 3 supplies).
-/

open Finset

namespace CollapseFromObservation

/-- The placements of `N` whole units among `k` parts. -/
def placements (k N : ℕ) : Finset (Fin k → ℕ) := Finset.Nat.antidiagonalTuple k N

theorem mem_placements {k N : ℕ} {n : Fin k → ℕ} : n ∈ placements k N ↔ ∑ i, n i = N :=
  Finset.Nat.mem_antidiagonalTuple

/-- The placements are in one-to-one correspondence with multisets of size `N` on `k` parts. -/
noncomputable def placementsEquivSym (k N : ℕ) : (placements k N) ≃ Sym (Fin k) N :=
  (Equiv.subtypeEquivRight fun _ => mem_placements).trans (Sym.equivNatSumOfFintype (Fin k) N).symm

/-- **Part 2, the count.** For `k ≥ 1` parts, `N` whole units have exactly `C(N + k - 1, k - 1)`
placements. Premises: none. -/
theorem card_placements (k N : ℕ) (hk : 1 ≤ k) :
    (placements k N).card = (N + k - 1).choose (k - 1) := by
  rw [Finset.card_eq_of_equiv_fintype (placementsEquivSym k N), Sym.card_sym_eq_choose,
    Fintype.card_fin]
  rw [show k + N - 1 = N + k - 1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- **Part 2, one unit.** The placements of one unit are exactly the `k` vectors with the whole
unit in one part. Premises: none. -/
theorem mem_placements_one {k : ℕ} {n : Fin k → ℕ} :
    n ∈ placements k 1 ↔ ∃ j, n = Pi.single j 1 := by
  rw [mem_placements]
  constructor
  · intro h
    have hex : ∃ j, n j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at h
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    have hsplit := Finset.add_sum_erase univ n (mem_univ j)
    rw [h] at hsplit
    have hj1 : n j = 1 := by omega
    have hrest : ∑ i ∈ univ.erase j, n i = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hrest
    funext i
    by_cases hij : i = j
    · subst hij; simp [hj1]
    · simp only [Pi.single_apply, hij, ite_false]
      exact hrest i (mem_erase.mpr ⟨hij, mem_univ i⟩)
  · rintro ⟨j, rfl⟩
    simp

/-- One unit among `k` parts has exactly `k` placements. Premises: none. -/
theorem card_placements_one (k : ℕ) : (placements k 1).card = k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rfl
  · rw [card_placements k 1 hk, show 1 + k - 1 = k by omega,
      Nat.choose_symm_of_eq_add (show k = (k - 1) + 1 by omega), Nat.choose_one_right]

/-- The action vector of a placement, `j ↦ n_j s`. -/
def placementAction {k : ℕ} (s : ℝ) (n : Fin k → ℕ) : Fin k → ℝ := fun j => (n j : ℝ) * s

/-- The action vectors in which every part carries a whole number of units and the total is
`N` units. -/
def WholeUnitVectors (k N : ℕ) (s : ℝ) : Set (Fin k → ℝ) :=
  {q | (∀ j, ∃ m : ℕ, q j = m * s) ∧ ∑ j, q j = N * s}

/-- **Part 2, the form Part 3 feeds.** For a unit `s > 0`, the action vectors with whole units in
every part and total `N s` are exactly the action vectors of the placements. Premises: none. -/
theorem wholeUnitVectors_eq_image {k N : ℕ} {s : ℝ} (hs : 0 < s) :
    WholeUnitVectors k N s = ((placements k N).image (placementAction s) : Set (Fin k → ℝ)) := by
  ext q
  simp only [WholeUnitVectors, Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe]
  constructor
  · rintro ⟨hwhole, htot⟩
    choose m hm using hwhole
    refine ⟨m, ?_, ?_⟩
    · rw [mem_placements]
      have : (∑ j, (m j : ℝ)) * s = (N : ℝ) * s := by
        rw [Finset.sum_mul, ← htot]
        exact Finset.sum_congr rfl fun j _ => (hm j).symm
      have h2 : (∑ j, (m j : ℝ)) = (N : ℝ) := mul_right_cancel₀ (ne_of_gt hs) this
      exact_mod_cast h2
    · funext j
      exact (hm j).symm
  · rintro ⟨m, hmem, rfl⟩
    refine ⟨fun j => ⟨m j, rfl⟩, ?_⟩
    rw [mem_placements] at hmem
    simp only [placementAction]
    rw [← Finset.sum_mul]
    exact_mod_cast congrArg (fun t : ℕ => (t : ℝ) * s) hmem

theorem placementAction_injective {k : ℕ} {s : ℝ} (hs : 0 < s) :
    Function.Injective (placementAction (k := k) s) := by
  intro m m' h
  funext j
  have := congrFun h j
  simp only [placementAction] at this
  exact_mod_cast mul_right_cancel₀ (ne_of_gt hs) this

/-- **Part 2, the count of admissible action vectors.** There are exactly
`C(N + k - 1, k - 1)` of them. Premises: none. -/
theorem card_wholeUnitVectors {k N : ℕ} {s : ℝ} (hs : 0 < s) (hk : 1 ≤ k) :
    ((placements k N).image (placementAction s)).card = (N + k - 1).choose (k - 1) := by
  rw [Finset.card_image_of_injective _ (placementAction_injective hs), card_placements k N hk]

/-- **Part 2, one unit, as action vectors.** With whole units in every part and a total of one
unit, the whole unit is in one part. Premises: none. -/
theorem wholeUnitVectors_one {k : ℕ} {s : ℝ} (hs : 0 < s) {q : Fin k → ℝ}
    (hq : q ∈ WholeUnitVectors k 1 s) : ∃ j, q = fun i => if i = j then s else 0 := by
  rw [wholeUnitVectors_eq_image hs] at hq
  simp only [coe_image, Set.mem_image, mem_coe] at hq
  obtain ⟨m, hm, rfl⟩ := hq
  obtain ⟨j, rfl⟩ := mem_placements_one.mp hm
  refine ⟨j, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij; simp [placementAction]
  · simp [placementAction, hij]

end CollapseFromObservation
