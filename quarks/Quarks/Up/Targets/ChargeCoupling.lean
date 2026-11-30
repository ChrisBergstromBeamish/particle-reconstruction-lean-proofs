import Mathlib
import Quarks.Core.Types

/-!
# Quarks.Up.Targets.ChargeCoupling (QS-02B): the frozen charge-coupling statements

**Uncertified goals.** Proposition definitions frozen in `quarks/reports/claims.json`; QS-09 concludes each
by name. Mathematics on the receiver Form (`Quarks.Core.Types.ChargeCoupling`), DERIVED on the UNTRACED
EQP1-EQP6, with canonical evolution an IMPORT from classical variational mechanics where used. The
electric signed reading enters only through the port `Electric.Port`.
-/

namespace Quarks.Up.Targets.ChargeCoupling

open Real Set Quarks.Core.Types.ChargeCoupling Quarks.Core.Types.Electric.Port

/-- **UP-T07, the force and its split over the shares.** `F_z = −∂_zU = −J_Q∂_zΩ`; with `J_Q = Σ_n J_n`,
`U = Σ_n ΩJ_n`, `F_z = Σ_n F_z^{(n)}` and `F_z^{(n)} = (J_n/J_Q)F_z` for `J_Q ≠ 0`. `III-up.md` section
III-11, "The interaction and its split over the shares". -/
def force_split_goal : Prop :=
  ∀ (K η z : ℝ) (S : Finset ℕ) (J : ℕ → ℝ),
    HasDerivAt (fun z => -interaction K (total S J) η z) (force K (total S J) η z) z ∧
      force K (total S J) η z = -(total S J * deriv (fun z => phaseRate K η z) z) ∧
      interaction K (total S J) η z = ∑ n ∈ S, phaseRate K η z * J n ∧
      force K (total S J) η z = ∑ n ∈ S, force K (J n) η z ∧
      (total S J ≠ 0 → ∀ n, force K (J n) η z = J n / total S J * force K (total S J) η z)

/-- **UP-T07, every canonical share persists.** The common planar rotation of the reciprocal response leaves
every canonical circulation `ε(X_n, P_n)` unchanged: no charge moves between shares or to the receiver.
`III-up.md` section III-11, "Every canonical share persists". -/
def share_persistence_goal : Prop :=
  ∀ (Φ : ℝ) (X P : ℝ × ℝ), circulation (rotate Φ X) (rotate Φ P) = circulation X P

/-- **UP-T08, the electric half: no centre force.** EQP4's interaction contains no external centre coordinate,
so its derivative in the centre position `X` is zero: "EQP4's direct centre force is exactly zero". `III-up.md`
section III-12 (end state: constructed on electric P1-P6 and EQP4) and section III-11. -/
def no_centre_force_goal : Prop :=
  ∀ (K J η z X : ℝ), HasDerivAt (fun _ : ℝ => interaction K J η z) 0 X

/-- **UP-T07, neutrality.** A whole with `J_Q = 0` gives `U = F_z = 0` at every `z`. `III-up.md` section III-11,
"Signs and neutrality". -/
def neutral_goal : Prop := ∀ (K η z : ℝ), interaction K 0 η z = 0 ∧ force K 0 η z = 0

/-- **Signs.** The equation is invariant under `(z, J_Q) ↦ (−z, −J_Q)` (the force reverses), and reversing the
source reverses `Ω` and `F_z` at fixed `z`. `III-up.md` section III-11; `III-antimatter.md` III-AM,
equation (17). -/
def signs_goal : Prop :=
  ∀ (K J η z : ℝ), interaction K (-J) η (-z) = interaction K J η z ∧
    force K (-J) η (-z) = -force K J η z ∧ phaseRate (-K) η z = -phaseRate K η z ∧
    force (-K) J η z = -force K J η z

/-- **The unit-proton pulse endpoint.** In EQP6's units (`η = ω = κ_E = 1`, `gq_Qq_sC = √3/8`), `λ = sin²t` on
`[0, π]` from rest: `z(π) = −0.286967010141`, `ż(π) = 0.001316359474` and controller work
`W(π) = 0.041175898856`, each to within `5·10⁻¹³`. `III-up.md` section III-11, "The pulse, with the work
account". The same statement as `Patterns.Analysis.Targets.ec_pulse_endpoint_goal`; its digits rest on the
open M leaf `Pilot.Leaf.MA.pulse_approx`. -/
def pulse_endpoint_goal : Prop :=
  ∀ z p W : ℝ → ℝ, z 0 = 0 → p 0 = 0 → W 0 = 0 →
    (∀ t ∈ Icc 0 π, HasDerivWithinAt z (p t) (Icc 0 π) t) →
    (∀ t ∈ Icc 0 π, HasDerivWithinAt p
      (-z t - 1 / 4 * (Real.sqrt 3 / 2) * Real.sin t ^ 2 * Real.cos (z t)) (Icc 0 π) t) →
    (∀ t ∈ Icc 0 π, HasDerivWithinAt W
      (1 / 4 * (Real.sqrt 3 / 2) * Real.sin (2 * t) * Real.sin (z t)) (Icc 0 π) t) →
    |z π - (-286967010141) / 10 ^ 12| ≤ 5 / 10 ^ 13 ∧
    |p π - 1316359474 / 10 ^ 12| ≤ 5 / 10 ^ 13 ∧
    |W π - 41175898856 / 10 ^ 12| ≤ 5 / 10 ^ 13

/-- **The work account.** On every solution of the pulse system the controller's work equals the receiver's
energy gain, `(p² + z²)/2 |₀^π = W(π)` (at `U(π) = 0`). `III-up.md` section III-11; the same equality as the
certified `Patterns.Analysis.IVP.ec_pulse_work`. -/
def pulse_work_goal : Prop :=
  ∀ z p W : ℝ → ℝ, z 0 = 0 → p 0 = 0 → W 0 = 0 →
    (∀ t ∈ Icc 0 π, HasDerivWithinAt z (p t) (Icc 0 π) t) →
    (∀ t ∈ Icc 0 π, HasDerivWithinAt p
      (-z t - 1 / 4 * (Real.sqrt 3 / 2) * Real.sin t ^ 2 * Real.cos (z t)) (Icc 0 π) t) →
    (∀ t ∈ Icc 0 π, HasDerivWithinAt W
      (1 / 4 * (Real.sqrt 3 / 2) * Real.sin (2 * t) * Real.sin (z t)) (Icc 0 π) t) →
    (p π ^ 2 + z π ^ 2) / 2 - (p 0 ^ 2 + z 0 ^ 2) / 2 = W π

end Quarks.Up.Targets.ChargeCoupling
