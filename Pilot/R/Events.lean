import Pilot.R.Leaves
import Patterns.Finite.Algebra
import Patterns.Finite.Joint

/-!
# Pilot.R.Events: the CE branch balances (track R, decomposition pilot, 29 November 2026)

Faithful statements and closures for `S.EVENT.momentum`, `T.EVENT.momentum` and `E2.P3.T.endstate`. The author's
setup (**HINT**, OPL-0006, `msg_714`, no ruling ID supplied), word for word: "A record isn't anything. It's just an
observation that collapses the wave function" / "Yes, and remember that our premise that it collapses everywhere at
once and separately in each internal dimension". No statement here puts a propagation time on the update, merges
spaces, or draws outcomes independently; the balances are those of the two supported branches of the CE apparatus,
each owner counted once, on the C-JUMP reset (**UNTRACED**), which the source names as their ground.
-/

namespace Pilot.R.Ev

/-- The owners of the CE point laboratory, each counted once (T305; `work/I-sp.md` 449-455): the spin wave with the
complete interaction, the top, the phase-keeping oscillator (buffer) and the pointer. -/
inductive Owner
  | spinInt | top | osc | pointer
  deriving DecidableEq, Fintype

/-- The initial energies in units `ΓQ` (T305): `21/4, 1/4, 1, 1/4`. -/
def initE : Owner → ℚ
  | .spinInt => 21 / 4 | .top => 1 / 4 | .osc => 1 | .pointer => 1 / 4

/-- The final energies on a branch with top-plus-spin-interaction change `D_σ` (the top stays at `1/4`, so the
change sits in the spin wave and interaction, T305), the pointer having released its `1/4`, and the oscillator
holding the buffer `B′` that the reset gives. -/
def finalE (D B' : ℚ) : Owner → ℚ
  | .spinInt => 21 / 4 + D | .top => 1 / 4 | .osc => B' | .pointer => 0

end Pilot.R.Ev

open Pilot.R.Ev

/-- **Faithful statement of `S.EVENT.momentum`** (S389). Source, S386-389: "the supported spin endpoint is ...
`S′_σ = σQn/2, L′ = L − (S′_σ − S)` ... In units `ΓQ`, the initial buffer is 1 and the pointer releases `1/4`. The
change of top plus spin-interaction energy is `D_σ = 1/4 − σ/2`. The two final buffers are `1 + 1/4 − D₊ = 3/2`
and `1 + 1/4 − D₋ = 1/2`. Both are positive. Each branch gives `ΔH = 0, ΔP = 0, Δ(S + L) = 0`." Its ground is
C-JUMP (`work/I-sp.md` 390-397: "C-JUMP preserves `X, P` ... `ΔH_loc = D_σ + (B′_σ − B) − E_R = 0`"), **UNTRACED**,
here the explicit hypothesis `H_C_JUMP` with `B = 1, E_R = 1/4`. For both signs and every centre, momentum, spin
and top data: the buffers, their positivity, and the three balances. Audit (LEAN-3, M): "Momentum is defined as 0
before and after, so Delta P = 0 holds by rfl; the C-JUMP premise (P preserved, UNTRACED) is not stated or
labelled (findings A5)." -/
def Pilot.Faithful.S_EVENT_momentum : Prop :=
  ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) → ∀ (Q : ℝ) (n X P S L X' P' L' : Fin 3 → ℝ) (B' : ℚ),
    Pilot.Leaf.H_C_JUMP X P X' P' S L (((σ : ℝ) * Q / 2) • n) L' 1 (1 / 4) (1 / 4 - (σ : ℚ) / 2) B' →
      B' = 1 + 1 / 4 - (1 / 4 - (σ : ℚ) / 2) ∧ (σ = 1 → B' = 3 / 2) ∧ (σ = -1 → B' = 1 / 2) ∧ 0 < B' ∧
      (1 / 4 - (σ : ℚ) / 2) + (B' - 1) - 1 / 4 = 0 ∧
      P' - P = 0 ∧ ((((σ : ℝ) * Q / 2) • n) + L') - (S + L) = 0

theorem Pilot.Closed.S_EVENT_momentum : Pilot.Faithful.S_EVENT_momentum := by
  intro σ hσ Q n X P S L X' P' L' B' ⟨_, hP, hL, hB⟩
  refine ⟨hB, fun h => by rw [hB, h]; norm_num, fun h => by rw [hB, h]; norm_num, ?_, by rw [hB]; ring,
    by rw [hP, sub_self], by rw [hL]; abel⟩
  rcases hσ with h | h <;> rw [hB, h] <;> norm_num

/-- **Faithful statement of `T.EVENT.momentum`** (T305). Source: "In the CE example the two branches have total
`27/4`. Spin plus interaction changes from `21/4` to `5` or `6`, the top stays at `1/4`, the pointer releases `1/4`,
and the oscillator changes from `1` to `3/2` or `1/2`. ... Count the momentum and energy of each owner, common
interaction and recipient once in each branch." Over the four owners, each counted once (a sum over `Owner`): the
initial total `27/4`; on each branch, with the reset `H_C_JUMP` (**UNTRACED**) giving the buffer, the final total
`27/4`, the printed final energies; the momenta of the owners, whatever they are, summing to a centre momentum that
the reset keeps; and the top's recoil keeping `S + L` (zero when the preparation has `L = −S`). Audit (LEAN-3, M):
"The momentum and angular conjuncts hold by definition (momenta defined 0, totals S + (-S)); no per-owner balance
or top recoil is used." -/
def Pilot.Faithful.T_EVENT_momentum : Prop :=
  (∑ o, initE o = 27 / 4) ∧
  ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) → ∀ (Q : ℝ) (n X P S L X' P' L' : Fin 3 → ℝ) (B' : ℚ)
    (p p' : Owner → Fin 3 → ℝ), P = ∑ o, p o → P' = ∑ o, p' o →
    Pilot.Leaf.H_C_JUMP X P X' P' S L (((σ : ℝ) * Q / 2) • n) L' 1 (1 / 4) (1 / 4 - (σ : ℚ) / 2) B' →
      ∑ o, finalE (1 / 4 - (σ : ℚ) / 2) B' o = 27 / 4 ∧
      finalE (1 / 4 - (σ : ℚ) / 2) B' Owner.spinInt = (if σ = 1 then 5 else 6) ∧
      finalE (1 / 4 - (σ : ℚ) / 2) B' Owner.osc = (if σ = 1 then 3 / 2 else 1 / 2) ∧
      finalE (1 / 4 - (σ : ℚ) / 2) B' Owner.top = initE Owner.top ∧
      initE Owner.pointer - finalE (1 / 4 - (σ : ℚ) / 2) B' Owner.pointer = 1 / 4 ∧
      ∑ o, p' o - ∑ o, p o = 0 ∧
      ((((σ : ℝ) * Q / 2) • n) + L') - (S + L) = 0 ∧
      (L = -S → (((σ : ℝ) * Q / 2) • n) + L' = 0)

theorem Pilot.Closed.T_EVENT_momentum : Pilot.Faithful.T_EVENT_momentum := by
  have huniv : (Finset.univ : Finset Owner) = {Owner.spinInt, Owner.top, Owner.osc, Owner.pointer} := by
    ext o; cases o <;> simp
  refine ⟨by rw [huniv]; simp [initE]; norm_num, ?_⟩
  intro σ hσ Q n X P S L X' P' L' B' p p' hp hp' ⟨_, hP, hL, hB⟩
  have hsum : ∀ D B'' : ℚ, ∑ o, finalE D B'' o = 21 / 4 + D + 1 / 4 + B'' + 0 := by
    intro D B''
    rw [huniv]; simp [finalE]; ring
  refine ⟨?_, ?_, ?_, rfl, by simp [initE, finalE], ?_, by rw [hL]; abel, fun h => by rw [hL, h]; abel⟩
  · rw [hsum, hB]; ring
  · rcases hσ with h | h <;> simp [finalE, h] <;> norm_num
  · rcases hσ with h | h <;> simp [finalE, h, hB] <;> norm_num
  · rw [← hp, ← hp', hP, sub_self]

/-- **Faithful statement of `E2.P3.T.endstate`** (T703, T252-T309; contract E2 row P3: "The common-history subset,
CE balances, fixed-total and capacity examples close on their fixtures."). The conjunction, each part stated by
its frozen statement (`type_of%`) except the CE balances, which are the faithful `T.EVENT.momentum` above: the
common-history subset, the fixed-total reading, the three-space fixture, the capacity and sampling counts, and the
CE balances of energy, momentum and angular momentum on C-JUMP. Audit (LEAN-3, M): "Subset and fixtures verified;
the end state 'CE balances close' includes momentum and angular balance, which Lean holds only by definition
(T.EVENT.momentum)." -/
def Pilot.Faithful.E2_P3_T_endstate : Prop :=
  (type_of% @Patterns.Finite.Algebra.common_history_subset.{0, 0, 0}) ∧
  (type_of% Patterns.Finite.Joint.fixed_total_reading) ∧
  (type_of% Patterns.Finite.Joint.three_space_fixture) ∧
  (type_of% Patterns.Finite.Joint.capacity_and_sampling) ∧
  Pilot.Faithful.T_EVENT_momentum

theorem Pilot.Closed.E2_P3_T_endstate : Pilot.Faithful.E2_P3_T_endstate :=
  ⟨@Patterns.Finite.Algebra.common_history_subset.{0, 0, 0}, Patterns.Finite.Joint.fixed_total_reading,
    Patterns.Finite.Joint.three_space_fixture, Patterns.Finite.Joint.capacity_and_sampling,
    Pilot.Closed.T_EVENT_momentum⟩
