import Mathlib
import Quarks.Core.Evidence

/-!
# Quarks.Up.Targets.Constants (QS-02B): the frozen statements of the constants procedure

**Uncertified goals.** Proposition definitions frozen in `quarks/reports/claims.json`; QS-10B (and QS-18 for
the joint system) concludes them, or reports the failed step and the status **unresolved** (`QS-01_plan.md`
section 7, step 6). The statements are on the one predicate `Quarks.Core.Evidence.Agrees` of an evidence
edition `d`; an edition that adds a forward map is a new edition with its own hash, and every affected
statement is rerun on it (step 8).

The strong form of freedom is `∀θ, Agrees d θ → ∃θ', Agrees d θ' ∧ x(θ') ≠ x(θ)`, after nonemptiness. The
three historical anchors are expected to fix `κ_Q`, `s_Q`, `G`, and the other 24 to be free on edition 1 (the
pilot's result on its predicate, `P_REPORT.md` section 1a); on the quark predicate both are goals until
proved. Labels: the anchors' reductions are the HIST atoms (Stokes drag, the stopping-potential work
relation and the torsion reduction IMPORT; the primitive-step identification UNTRACED); the candidates'
forward equations come from the Forms, whose selections are UNTRACED.
-/

namespace Quarks.Up.Targets.Constants

open Quarks.Core.Evidence

/-- **Nonemptiness.** Some point agrees with every row of the edition `d`. Section 7, step 6. -/
def nonempty_goal (d : Data) : Prop := ∃ θ : Theta, Agrees d θ

/-- **Freedom in the strong form.** Every point that agrees with `d` has a partner that also agrees and
differs in the constant `x`. Section 7, step 6. -/
def unfixed_goal (d : Data) (x : Const) : Prop :=
  ∀ θ : Theta, Agrees d θ → ∃ θ' : Theta, Agrees d θ' ∧ θ'.c x ≠ θ.c x

/-- **Identification.** Two points that agree on the rows `J` of `d` agree on the constant `x`. Section 7,
step 5. -/
def fixed_by_goal (d : Data) (J : Set RowKey) (x : Const) : Prop :=
  ∀ θ θ' : Theta, AgreesOn J d θ → AgreesOn J d θ' → θ.c x = θ'.c x

/-- **A row that cannot be dropped.** Without row `r`, the rows `J` leave `x` free: an omission witness exists.
Section 7, step 7. -/
def needed_goal (d : Data) (J : Set RowKey) (r : RowKey) (x : Const) : Prop :=
  ∃ θ θ' : Theta, OmissionWitness (J \ {r}) d (fun θ => θ.c x) θ θ'

/-- **The historical baseline, for every observed value.** Some point agrees with edition 1; for every data `d`
the three anchors fix `κ_Q`, `s_Q` and `G`; and for every data `d` each of the other 24 constants is free in
the strong form. Manuscript section 3.5 ("This holds for every observed value"); `P_REPORT.md` sections 1a
and 7 (item 12, "Every 'not yet fixed' is proved for every observed value"); section 7, step 3. -/
def baseline_goal : Prop :=
  nonempty_goal Row.edition1 ∧
    (∀ (d : Data), ∀ x ∈ ({Const.κQ, Const.sQ, Const.G} : Set Const), fixed_by_goal d
      ({RowKey.anchor .oil, RowKey.anchor .voltage, RowKey.anchor .torsion} : Set RowKey) x) ∧
    ∀ (d : Data) (x : Const), x ∉ ({Const.κQ, Const.sQ, Const.G} : Set Const) → unfixed_goal d x

/-- **The 24 named observations fix the rest.** Two points that reproduce the three anchors of `d` and read the
same 24 candidate values are equal in all 27 constants. `P_REPORT.md` section 1a, "The full-rank theorem". -/
def full_rank_goal (d : Data) : Prop :=
  ∀ θ θ' : Theta,
    AgreesOn ({RowKey.anchor .oil, RowKey.anchor .voltage, RowKey.anchor .torsion} : Set RowKey) d θ →
    AgreesOn ({RowKey.anchor .oil, RowKey.anchor .voltage, RowKey.anchor .torsion} : Set RowKey) d θ' →
    (∀ o : Candidate, Obs.candidate o θ = Obs.candidate o θ') → ∀ x : Const, θ.c x = θ'.c x

end Quarks.Up.Targets.Constants
