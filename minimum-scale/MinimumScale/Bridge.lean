import MinimumScale.Action
import MinimumScale.Pairing

/-!
# A calibrated turn used for the positive packet test

HINT, msg_714: "Yes, and remember that our premise that it collapses everywhere at once
and separately in each internal dimension"
The reading J belongs to the declared whole cycle. Only J = Q on this family allows
its least positive reading to enter the published packet-action argument.
-/

namespace MinimumScale

open MeasureTheory CollapseFromObservation.Trips

theorem step_from_trips {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} (P : MS.Packet μ)
    (x : MS.Space) (t : ℝ) {R : TripRoutes} {J s hbar c cap η ηmax : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hQ : 0 < P.Q) (hcycle : J = P.Q) (hcal : s = hbar)
    (hphase : TripPhase s (2 * Real.pi * J) R) (hw : R.WaveExists)
    (hA4 : ‖P.pairing x t‖ ≤ η) (hA5 : ∀ j, ‖P.k j‖ ≤ P.ω j / c)
    (hA6 : 0 < P.E ∧ P.E ≤ cap) (hA7 : η ≤ ηmax ∧ ηmax < 1) :
    0 < (1 - ηmax) * hbar * c / cap ∧
    (1 - ηmax) * hbar * c / cap ≤ ‖x‖ + c * |t| := by
  have ha := Action.calibrated_packet hs hQ hcycle hcal hphase hw
  exact P.ms26 x t (hcal ▸ hs) hc ha.1 hA4 hA5 hA6 hA7

/-- Uniform across the declared accessible class. Its elements are accepted comparisons
on this one space. Both the cap and the margin precede the quantifier over comparisons. -/
theorem observer_class {ι T : Type*} [MeasurableSpace ι] {μ : Measure ι}
    (accepted : Set T) (P : T → MS.Packet μ) (x : T → MS.Space) (t η : T → ℝ)
    {s c cap ηmax : ℝ} (hs : 0 < s) (hc : 0 < c) (hmax : ηmax < 1)
    (hA1 : ∀ z ∈ accepted, ∃ n : ℕ+, (P z).Q = (n : ℝ) * s)
    (hA4 : ∀ z ∈ accepted, ‖(P z).pairing (x z) (t z)‖ ≤ η z)
    (hA5 : ∀ z ∈ accepted, ∀ j, ‖(P z).k j‖ ≤ (P z).ω j / c)
    (hA6 : ∀ z ∈ accepted, 0 < (P z).E ∧ (P z).E ≤ cap)
    (hA7 : ∀ z ∈ accepted, η z ≤ ηmax) :
    ∀ z ∈ accepted, 0 < (1 - ηmax) * s * c / cap ∧
      (1 - ηmax) * s * c / cap ≤ ‖x z‖ + c * |t z| :=
  fun z hz => (P z).ms26 (x z) (t z) hs hc (hA1 z hz) (hA4 z hz) (hA5 z hz)
    (hA6 z hz) ⟨hA7 z hz, hmax⟩

end MinimumScale
