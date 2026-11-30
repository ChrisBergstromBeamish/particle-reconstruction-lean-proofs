import Mathlib
import Pilot.MA.Leaves
import Pilot.MA.Closures
import Pilot.MA.Splits
import Pilot.MA.Proofs
import Pilot.MA.ProofsTaylor
import Pilot.MA.ProofsParseval
import Pilot.MA.ProofsReadout

/-!
# Pilot.MA.Assembled: closures obtained from a proved split and proved leaves

A goal whose split is proved and all of whose leaves are proved (kind M, `Pilot.Proof.MA.*`) is
closed here by name, without hypotheses.
-/

namespace Pilot.Closed

/-- `G.STROKE`, G397-398: the series solution, from its split and its three proved leaves. -/
theorem stroke_series_goal_closed : Patterns.Analysis.Targets.stroke_series_goal :=
  Pilot.Split.stroke_series_goal_split Pilot.Proof.MA.stroke_majorant
    Pilot.Proof.MA.majorant_summable Pilot.Proof.MA.power_series_deriv

end Pilot.Closed

namespace Pilot.Proof.MA

/-- The leaf `stroke_series` is the frozen `stroke_series_goal`, now closed. -/
theorem stroke_series : Pilot.Leaf.MA.stroke_series := Pilot.Closed.stroke_series_goal_closed

end Pilot.Proof.MA

namespace Pilot.Closed

/-- `G.STROKE`, G396-400; D2 `tidal_stroke`: the printed endpoint digits to `5·10⁻¹³`, from its
split and its three proved leaves. -/
theorem tidal_stroke_goal_closed : Patterns.Analysis.Targets.tidal_stroke_goal :=
  Pilot.Split.tidal_stroke_goal_split Pilot.Proof.MA.stroke_series Pilot.Proof.MA.stroke_tail
    Pilot.Proof.MA.stroke_partial

/-- `G.PROFILE`, G427-431; D2 `external_moment_bound`: from its split and the proved Taylor leaf. -/
theorem external_moment_bound_goal_closed : Patterns.Analysis.Targets.external_moment_bound_goal :=
  Pilot.Split.external_moment_bound_goal_split Pilot.Proof.MA.taylor3

/-- `W.TRACE.QCFIGE` at Q243-273 (F414): the energy of `C¹` fixed-end data equals its sine-mode
sum, from its split and the two proved completeness leaves. -/
theorem electric_modal_identification_goal_closed :
    Patterns.Analysis.Targets.electric_modal_identification_goal :=
  Pilot.Split.electric_modal_identification_goal_split Pilot.Proof.MA.sine_parseval
    Pilot.Proof.MA.cosine_parseval

/-- `Q.MOM`, Q342: the full-time averaged signed cosine moment is `−J_k/2` on the whole
finite-energy modal domain, from its split and the proved interchange leaf. -/
theorem signed_cosine_readout_finite_energy_goal_closed :
    Patterns.Analysis.Targets.signed_cosine_readout_finite_energy_goal :=
  Pilot.Split.signed_cosine_readout_finite_energy_goal_split Pilot.Proof.MA.readout_interchange

end Pilot.Closed
