import CollapseFromObservation.Basic

set_option linter.style.header false

/-!
# Part 1, the mathematics: conservation alone leaves uncountably many splits

The author, msg_846, on the session's sentence "Without an observation: conservation alone leaves
infinitely many ways to split the whole. This is mathematics, and it should certify.":
"Yes, and I think we can anchor it on observations, such as that particles take all possible
paths."

For `k ≥ 2` parts and a positive whole `Q`, the set of nonnegative share vectors with sum `Q`
(the only condition conservation of the whole places on a split) is not countable. The proof maps
the interval `[0, Q]` injectively into it, `t ↦ (t, Q - t, 0, …, 0)`, and the interval has the
cardinality of the continuum.

Premises: none. This is mathematics.
-/

open Finset

namespace CollapseFromObservation

/-- The split `(t, Q - t, 0, …, 0)` of the whole `Q` over two chosen parts. -/
noncomputable def twoPartSplit {k : ℕ} (i₀ i₁ : Fin k) (Q t : ℝ) : Fin k → ℝ :=
  Pi.single i₀ t + Pi.single i₁ (Q - t)

theorem twoPartSplit_mem {k : ℕ} {i₀ i₁ : Fin k} {Q t : ℝ}
    (ht : t ∈ Set.Icc 0 Q) : twoPartSplit i₀ i₁ Q t ∈ ShareSet k Q := by
  obtain ⟨ht0, htQ⟩ := ht
  refine ⟨fun i => ?_, ?_⟩
  · unfold twoPartSplit
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  · unfold twoPartSplit
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib]
    simp

theorem twoPartSplit_injOn {k : ℕ} {i₀ i₁ : Fin k} (h01 : i₀ ≠ i₁) (Q : ℝ) :
    Set.InjOn (twoPartSplit i₀ i₁ Q) (Set.Icc 0 Q) := by
  intro s _ t _ hst
  have h := congrFun hst i₀
  unfold twoPartSplit at h
  simpa [Pi.single_apply, h01] using h

/-- **Part 1, the mathematics.** For `k ≥ 2` parts and a positive whole `Q`, conservation of the
whole leaves uncountably many share vectors. Premises: none. -/
theorem shareSet_not_countable {k : ℕ} (hk : 2 ≤ k) {Q : ℝ} (hQ : 0 < Q) :
    ¬ (ShareSet k Q).Countable := by
  intro hS
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  have hmaps : Set.MapsTo (twoPartSplit (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ Q)
      (Set.Icc 0 Q) (ShareSet k Q) := fun t ht => twoPartSplit_mem ht
  have hIcc : (Set.Icc (0 : ℝ) Q).Countable :=
    hmaps.countable_of_injOn (twoPartSplit_injOn h01 Q) hS
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real hQ] at hIcc
  exact absurd hIcc (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- The same set is infinite. Premises: none. -/
theorem shareSet_infinite {k : ℕ} (hk : 2 ≤ k) {Q : ℝ} (hQ : 0 < Q) :
    (ShareSet k Q).Infinite :=
  fun hfin => shareSet_not_countable hk hQ hfin.countable

/-- Among these splits there are spread ones: `(Q/2, Q/2, 0, …)` gives two parts a positive
share. Premises: none. -/
theorem exists_spread_split {k : ℕ} (hk : 2 ≤ k) {Q : ℝ} (hQ : 0 < Q) :
    ∃ p ∈ ShareSet k Q, Spread p := by
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  refine ⟨twoPartSplit ⟨0, by omega⟩ ⟨1, by omega⟩ Q (Q / 2),
    twoPartSplit_mem ⟨by linarith, by linarith⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, h01, ?_, ?_⟩
  · simp [twoPartSplit, h01]
    linarith
  · simp [twoPartSplit, Ne.symm h01]
    linarith

end CollapseFromObservation
