import Mathlib
import Quarks.Core.Types

/-!
# Quarks.Up.Targets.Flavour (QS-02B): the frozen flavour statements of the up construction

**Uncertified goals.** Proposition definitions frozen in `quarks/reports/claims.json`; QS-05 concludes each
by name. Mathematics on the flavour Form (`Quarks.Core.Types.Flavour`), DERIVED on the UNTRACED flavour
P1-P6; the index assignment `n_u = 1`, `n_d = 2` of the example is UP-N1 (UNTRACED), named in
`claims.json` where a claim uses it. Units `𝓘_F = ω₁ = 1` where stated.
-/

namespace Quarks.Up.Targets.Flavour

open Real Quarks.Core.Types.Flavour

/-- **The example's shares.** Indices `n_u = 1`, `n_d = 2` with action shares `2/3` and `1/3` of `Q_F`: the
modal energies `ω₁ · 2Q_F/3` and `2ω₁ · Q_F/3` are equal and total `4ω₁Q_F/3`. `III-up.md` section III-09,
the flavour row. -/
def example_shares_goal : Prop :=
  ∀ ω₁ QF : ℝ, ω₁ * (2/3 * QF) = 2 * ω₁ * (1/3 * QF) ∧ ω₁ * (2/3 * QF) + 2 * ω₁ * (1/3 * QF) = 4/3 * ω₁ * QF

/-- **The flavour energy of the `d → u` change.** Moving action `Q_F/3` from index `n_d` to `n_u` at fixed total
changes the flavour energy by `(n_u − n_d) ω₁ Q_F/3`: on UP-N1's `n_u = 1`, `n_d = 2` it is the release
`−ω₁Q_F/3`, and its sign is negative exactly when `n_u < n_d`. `III-up.md` section III-13. -/
def transition_energy_goal : Prop :=
  ∀ ω₁ QF : ℝ, 0 < ω₁ * QF → ∀ nu nd : ℕ,
    let ΔE : ℝ := (nu : ℝ) * ω₁ * (QF / 3) - (nd : ℝ) * ω₁ * (QF / 3)
    (nu = 1 → nd = 2 → ΔE = -(ω₁ * QF / 3)) ∧ (ΔE < 0 ↔ nu < nd)

/-- **The neighbouring-mode overlap.** For the multiplication source `w = cos(πξ/L)` and the profiles
`φ_n = √2 sin(nπξ/L)`, `F_{mn} = (δ_{m,n+1} + δ_{m,n−1})/2`. `III-up.md` sections III-13 and III-29;
certified upstream as `Patterns.Analysis.Spectra.flavour_multiplication_matrix`. -/
def neighbour_overlap_goal : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (m n : ℕ), 0 < m → 0 < n →
    1 / L * ∫ ξ in (0:ℝ)..L, profile L m ξ * (cos (π / L * ξ) * profile L n ξ) =
      ((if m = n + 1 then 1 else 0) + (if m + 1 = n then 1 else 0)) / 2

/-- **The driven port transfer.** For `ω = j ≥ 1` and `T = 2π`, the drive `f = −2𝓘ωh sin(ωt)/T` carries
mode `j` from `a` at rest to `a + h` at rest, its closed-form solution solves `𝓘(ẍ + ω²x) = f`, and the port
work is `𝓘ω²(ah + h²/2)`. `III-up.md` section III-13, "The flavour change as a driven transfer"
(I-fl G4). -/
def port_transfer_goal : Prop :=
  ∀ (I a h : ℝ) (j : ℕ), 0 < I → 0 < j →
    let ω : ℝ := j
    let T : ℝ := 2 * π
    (∀ t, HasDerivAt (fun s => portSolution a h ω T s) (portVelocity a h ω T t) t) ∧
      (∀ t, HasDerivAt (fun s => portVelocity a h ω T s)
        (portForce I ω h T t / I - ω ^ 2 * portSolution a h ω T t) t) ∧
      portSolution a h ω T 0 = a ∧ portVelocity a h ω T 0 = 0 ∧
      portSolution a h ω T T = a + h ∧ portVelocity a h ω T T = 0 ∧
      ∫ t in (0:ℝ)..T, portForce I ω h T t * portVelocity a h ω T t = I * ω ^ 2 * (a * h + h ^ 2 / 2)

/-- **The worked port numbers.** `(x₁, x₂) = (√2, 0) → (0, 1)` in `𝓘_F = ω₁ = 1`: mode 1 with `a = √2`,
`h = −√2` has work `−1`, mode 2 with `a = 0`, `h = 1` has work `+2`; the source supplies `1` net.
`III-up.md` section III-13; the program, block 11. -/
def port_example_goal : Prop :=
  (1:ℝ) * 1 ^ 2 * (√2 * (-√2) + (-√2) ^ 2 / 2) = -1 ∧ (1:ℝ) * 2 ^ 2 * (0 * 1 + 1 ^ 2 / 2) = 2 ∧
    √2 + (-√2) = 0 ∧ (-1:ℝ) + 2 = 1

/-- **A pure mode keeps its energy.** Free evolution at `x = A cos(ωτ + φ)` holds `E = 𝓘ω²A²/2` at every
clock reading. Manuscript section 2.3; `III-up.md` section III-09. -/
def pure_mode_goal : Prop :=
  ∀ (I ω A φ τ : ℝ),
    I / 2 * ((A * ω * sin (ω * τ + φ)) ^ 2 + ω ^ 2 * (A * cos (ω * τ + φ)) ^ 2) = modeEnergy I ω A

/-- **UP-T and III-30, six indices for six names.** The flavour dynamics does not select the up index: six
indices for six external names leave `6! = 720` bijections before a tag is supplied. `III-up.md`
section III-30. -/
def bijection_count_goal : Prop := Fintype.card (Equiv.Perm (Fin 6)) = 720

/-- **The alias set on the timing domain.** Multiplying a gap by `k` and dividing the spacing by `k` keeps the
rate, and shifting both indices of a pair keeps the gap. Manuscript section 2.3, "The match". -/
def alias_goal : Prop :=
  (∀ (Ω : ℝ) (d k : ℕ), 0 < k → ((d * k : ℕ) : ℝ) * (Ω / k) = d * Ω) ∧
    ∀ m n s : ℕ, ((n + s : ℕ) : ℤ) - ((m + s : ℕ) : ℤ) = (n : ℤ) - m

end Quarks.Up.Targets.Flavour
