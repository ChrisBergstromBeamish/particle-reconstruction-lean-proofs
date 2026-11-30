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
-- TRIP-1, 30 November 2026: the whole turn from self-interference (a side proof). `TripsTargets`
-- states goals that are not proved and is not certified; the other Trips modules are certified.
import CollapseFromObservation.TripsMath
import CollapseFromObservation.TripsWholeTurn
import CollapseFromObservation.TripsCycles
import CollapseFromObservation.TripsColour
import CollapseFromObservation.TripsFibreData
import CollapseFromObservation.TripsTargets
-- DOMAIN-1, 30 November 2026: the domain of the whole-unit test, both readings (a side proof).
-- `DomainTargets` states goals that are not proved and is not certified; the other Domain
-- modules are certified.
import CollapseFromObservation.DomainReadings
import CollapseFromObservation.DomainWaves
import CollapseFromObservation.DomainCollapse
import CollapseFromObservation.DomainObservation
import CollapseFromObservation.DomainTargets
