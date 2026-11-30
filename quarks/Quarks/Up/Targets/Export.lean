import Mathlib
import Quarks.Up.Targets.Electric
import Quarks.Up.Targets.Colour
import Quarks.Up.Targets.Flavour
import Quarks.Up.Targets.Spin
import Quarks.Up.Targets.Inertia
import Quarks.Up.Targets.GravCoupling
import Quarks.Up.Targets.ChargeCoupling
import Quarks.Up.Targets.Anti
import Quarks.Up.Targets.Wholes

/-!
# Quarks.Up.Targets.Export (QS-02B): the two up verdicts, at their source strength

**Uncertified goals.** Proposition definitions frozen in `quarks/reports/claims.json`; QS-11 concludes them by
name and delivers UP-V1 and UP-V2 separately.

Each verdict has three parts in its source, and only the first is a Lean statement:

1. **conditionally constructed**: the readings, persistence, additivity, the absent separate spin, rest-energy
   and gravitational readings, and (for UP-V2) the reversal, written below as the conjunction of the frozen
   step statements that carry them;
2. **conditional on**: the premise atoms listed for the verdict's claim in `claims.json` (`h_heads`) and the
   COND conditions named there; the exclusion of a separated up is its own claim,
   `Quarks.Up.Targets.Electric.fractional_product_excluded_goal`, on CU-P11;
3. **stopped at**: the missing laboratory-to-mode registration of the modal probe on independently tagged
   wholes, and the missing joint preparation map I-orth (4). These are relationships not yet derived; they
   are recorded in `claims.json` as exact stops, and QS-11 registers them as R leaves.
-/

namespace Quarks.Up.Targets.Export

/-- **UP-V1, the up quark, its constructed part.** An up share: a Fourier component of an admitted whole that
carries the modal circulation `+2/3 s_*` (UP-E1, the circle readings and the thirds proton); it persists
exactly in free evolution, under the charge-coupling receiver and through the CE event (the spectator
statement); it adds without cross terms in distinct modes (modal additivity; same-mode coherent shares are the
contrast); the value `2/3` is a preparation datum (the share family: every real share inside a returning whole
is admitted) and the least-energy proton has no fractional share (the least-energy whole); it has the colour
line `+1/3` on the line assignment and the flavour index `n_u` on UP-N1; and it has no separate spin reading
(coherent shares), no separate rest energy (one centre reading fixes one carried sum) and no separate
gravitational response (the own-clock motion and the monopole release). `III-up.md` section III-33, UP-V1. -/
def up_verdict_goal : Prop :=
  Quarks.Up.Targets.Electric.signed_cosine_readout_goal ∧
    Quarks.Up.Targets.Electric.circle_readings_goal ∧ Quarks.Up.Targets.Electric.thirds_proton_goal ∧
    Quarks.Up.Targets.Electric.modal_persistence_goal ∧
    Quarks.Up.Targets.ChargeCoupling.share_persistence_goal ∧ Quarks.Up.Targets.Wholes.ce_spectator_goal ∧
    Quarks.Up.Targets.Electric.modal_additivity_goal ∧ Quarks.Up.Targets.Electric.same_mode_goal ∧
    Quarks.Up.Targets.Electric.share_family_goal ∧ Quarks.Up.Targets.Electric.least_energy_whole_goal ∧
    Quarks.Up.Targets.Electric.least_energies_goal ∧ Quarks.Up.Targets.Colour.three_line_goal ∧
    Quarks.Up.Targets.Flavour.example_shares_goal ∧ Quarks.Up.Targets.Spin.coherent_shares_goal ∧
    Quarks.Up.Targets.Inertia.one_sum_goal ∧ Quarks.Up.Targets.GravCoupling.own_clock_motion_goal ∧
    Quarks.Up.Targets.GravCoupling.monopole_release_goal

/-- **UP-V2, the anti-up quark, its constructed part.** The reversed share `𝒞`(up share): circulation
`−2/3 s_*`, colour line `−1/3`, the same flavour index and energy (`D` preserves every mode energy and the
marked reflection the colour energy, so the carried total `E₀` and `D_G` are unchanged), `𝒞² = 1`, equal
gravitational and inertial responses (the identity factors of `𝒞` on the inertia and gravitational-coupling
waves, with the own-clock motion, the monopole release and the tidal term, each a function of `E₀` and `D`
only), and the reversed electric response. `III-up.md` section III-33, UP-V2; section III-10 (iii). -/
def anti_up_verdict_goal : Prop :=
  Quarks.Up.Targets.Anti.involution_goal ∧ Quarks.Up.Targets.Anti.reversal_readings_goal ∧
    Quarks.Up.Targets.Electric.reflection_goal ∧ Quarks.Up.Targets.Colour.reflection_goal ∧
    Quarks.Up.Targets.Anti.reversed_family_goal ∧ Quarks.Up.Targets.Anti.spin_factor_goal ∧
    Quarks.Up.Targets.ChargeCoupling.signs_goal ∧ Quarks.Up.Targets.GravCoupling.own_clock_motion_goal ∧
    Quarks.Up.Targets.GravCoupling.monopole_release_goal ∧ Quarks.Up.Targets.GravCoupling.tidal_release_goal

end Quarks.Up.Targets.Export
