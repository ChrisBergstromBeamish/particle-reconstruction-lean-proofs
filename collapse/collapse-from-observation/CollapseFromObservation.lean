-- COLLAPSE-1, 29 November 2026: collapse from observation, in Lean.
-- The root module imports every module of the library. `Targets` states goals that are not
-- proved and is not certified; every other module is certified (no sorry, admit, axiom
-- declaration or native_decide; standard axioms only).
import CollapseFromObservation.Basic
import CollapseFromObservation.Shares
import CollapseFromObservation.Anchor
import CollapseFromObservation.AlwaysCollapse
import CollapseFromObservation.Placements
import CollapseFromObservation.Admission
import CollapseFromObservation.Joint
import CollapseFromObservation.Bridge
import CollapseFromObservation.Chances
import CollapseFromObservation.Targets
