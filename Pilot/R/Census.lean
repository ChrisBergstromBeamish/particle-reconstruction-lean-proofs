import Patterns.Finite.Census
import Pilot.R.Parse

/-!
# Pilot.R.Census: the sign test on printed central values (track R, decomposition pilot, 29 November 2026)

Faithful statements and closures for `V.I.sign` (I197) and `T.EXTRA.242.positive` (T242, T19). The audit found
that `Census.point_counts` counts point cells only and that the generated `central` field carries no sign. Here the
printed central value of every point cell is read **in Lean, from the verbatim cell text** `Row.e` that agent A's
generator transcribed (`Pilot.R.Parse.printedCentral`: the leading signed decimal, a minus sign included), and its
positivity is checked by the kernel on all 1,280 rows. The listings are evaluations and assignments (**IMPORT**).
-/

open Patterns.Finite.Census

namespace Pilot.R.Cen

/-- The sign test of one row: a point cell whose printed central value reads as a positive number. -/
def passes (x : Row) : Bool :=
  kind x != Kind.point ||
    match Pilot.R.Parse.printedCentral x.e with
    | some c => decide (0 < c)
    | none => false

lemma frozen_all : frozenRows.all passes = true := by decide +kernel
lemma wide_all : wideRows.all passes = true := by decide +kernel

lemma of_all {rows : List Row} (h : rows.all passes = true) :
    ∀ x ∈ rows, kind x = Kind.point → ∃ c, Pilot.R.Parse.printedCentral x.e = some c ∧ 0 < c := by
  intro x hx hk
  have := List.all_eq_true.1 h x hx
  simp only [passes, hk, bne_self_eq_false, Bool.false_or] at this
  revert this
  cases hc : Pilot.R.Parse.printedCentral x.e with
  | none => simp
  | some c => intro h; exact ⟨c, rfl, by simpa using h⟩

end Pilot.R.Cen

/-- **Faithful statement of `V.I.sign`** (I197). Source: "In the domain of real whole-energy **point** entries the
predicate is `D_i > 0`, with `D_i` localized by `I_i`. All 78 frozen and all 622 wider point-entry rows pass the sign
test on their printed central values." Every point cell of the frozen list and of the wider listing has a printed
central value, read from its verbatim text, that is positive; and the point cells number 78 and 622. Audit (LEAN-3,
M): "Docstring says positive; statement only counts kind=point; no D_i>0 test, and central's regex drops a minus
sign. True on the data (own check), not in Lean". -/
def Pilot.Faithful.V_I_sign : Prop :=
  (∀ x ∈ frozenRows, kind x = Kind.point → ∃ c, Pilot.R.Parse.printedCentral x.e = some c ∧ 0 < c) ∧
  (∀ x ∈ wideRows, kind x = Kind.point → ∃ c, Pilot.R.Parse.printedCentral x.e = some c ∧ 0 < c) ∧
  frozenRows.countP (fun x => kind x == Kind.point) = 78 ∧
  wideRows.countP (fun x => kind x == Kind.point) = 622

theorem Pilot.Closed.V_I_sign : Pilot.Faithful.V_I_sign :=
  ⟨Pilot.R.Cen.of_all Pilot.R.Cen.frozen_all, Pilot.R.Cen.of_all Pilot.R.Cen.wide_all,
    point_counts.1, point_counts.2⟩

/-- **Faithful statement of `T.EXTRA.242.positive`** (T242, T19). Source, T242: "All 78 frozen and 622 wider
non-quark real point entries have positive central whole energy." The same sign test as `V.I.sign` (point cells
exclude the quark scheme entries by `Census.kind`). Audit (LEAN-3, M): "Docstring: 'positive real non-quark central
points'; statement counts kind = point only. Positivity is unstated and the generated central field is
unsigned." -/
def Pilot.Faithful.T_EXTRA_242_positive : Prop := Pilot.Faithful.V_I_sign

theorem Pilot.Closed.T_EXTRA_242_positive : Pilot.Faithful.T_EXTRA_242_positive := Pilot.Closed.V_I_sign
