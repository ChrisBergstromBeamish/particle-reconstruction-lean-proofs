import Mathlib
import Quarks.Core.Types

/-!
# Quarks.Up.Targets.Inertia (QS-02B): the frozen inertia statements of the up construction

**Uncertified goals.** Proposition definitions frozen in `quarks/reports/claims.json`; QS-07 concludes each
by name. Mathematics on the inertia Form (`Quarks.Core.Types.Inertia`), DERIVED on the UNTRACED IP1, IP2,
IP4 and the IP3 coupling, with the IP3 clock `k = √(1 − V²/C²)` an IMPORT from local special relativity
and, for a moving whole, RP premise 2 (held by the author, IMPORT where named).
-/

namespace Quarks.Up.Targets.Inertia

open Real Quarks.Core.Types.Inertia

/-- **A standing wave for every positive store energy.** For `κ, ν > 0` and a degree `n ≥ 1`, every positive
energy `E` has an amplitude `A` with `κA²n²ν²/2 = E`. Manuscript section 2.5; `III-up.md` section III-09,
the inertia row. -/
def standing_wave_goal : Prop :=
  ∀ (κ ν E : ℝ) (n : ℕ), 0 < κ → 0 < ν → 0 < E → 0 < n → ∃ A : ℝ, modeEnergy κ A ν n = E

/-- **The own-clock derivative.** For a store with rest Lagrangian `L₀(w) = (m/2)w² − U`, the own-clock action
`k L₀(ẏ/k)` has `∂_k = −((m/2)(ẏ/k)² + U) = −E₀` at fixed `ẏ`. `III-up.md` section III-09, "Centre"
(`∂_kL = −E₀`). -/
def own_clock_goal : Prop :=
  ∀ (m U ydot k : ℝ), 0 < k →
    HasDerivAt (fun k => ownClockAction (fun w => m / 2 * w ^ 2 - U) ydot k)
      (-(m / 2 * (ydot / k) ^ 2 + U)) k

/-- **The centre response of a carried total.** On the timelike branch `|V| < C`: `H² − C²P² = E₀²` for
`P = E₀V/(C²k)`, `H = E₀/k`; at zero speed `P = 0` and `∂P/∂V|₀ = E₀/C²`. `III-up.md` sections III-09 and
III-10 (`∂P_i/∂V_j|₀ = (E₀/c²)δ_ij`); manuscript section 2.5. -/
def centre_goal : Prop :=
  (∀ (E₀ C V : ℝ), 0 < C → |V| < C →
      centreEnergy E₀ V C ^ 2 - C ^ 2 * centreMomentum E₀ V C ^ 2 = E₀ ^ 2) ∧
    ∀ (E₀ C : ℝ), 0 < C →
      centreMomentum E₀ 0 C = 0 ∧ HasDerivAt (fun V => centreMomentum E₀ V C) (E₀ / C ^ 2) 0

/-- **One centre reading fixes one sum.** A centre measurement at one velocity reads the carried total; every
redistribution among `n` carried stores that keeps the total leaves the reading, and for `n ≥ 2` such a
redistribution is nonzero (`n − 1` undetermined redistributions). `III-up.md` section III-09, "The single
energy count and the identity exported". -/
def one_sum_goal : Prop :=
  (∀ (n : ℕ) (e δ : Fin n → ℝ), ∑ i, δ i = 0 → ∑ i, (e i + δ i) = ∑ i, e i) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ δ : Fin n → ℝ, δ ≠ 0 ∧ ∑ i, δ i = 0

end Quarks.Up.Targets.Inertia
