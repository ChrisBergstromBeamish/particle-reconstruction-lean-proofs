import Mathlib
import Quarks.Core.Types

/-!
# Quarks.Up.Targets.Electric (QS-02B): the frozen electric statements of the up construction

**Uncertified goals.** Every declaration is a proposition definition, frozen by its sha256 in
`quarks/reports/claims.json`; listing a goal here earns no proof status. QS-03 concludes each by name.

The statements are mathematics on the electric Form (`Quarks.Core.Types.Electric`). A claim that is
physical names its premise atoms in `claims.json` (`h_heads`); the closure may assume exactly those. The
model units of `III-up.md` section III-18 are `L = π`, `v = μ = s_* = 1`, `α = 2/π`, `ω_n = n`.

Labels: every statement here is DERIVED mathematics on the electric Form, whose physical selections
(electric P1-P6) are UNTRACED; CU-P11 enters only `fractional_product_excluded_goal`.
-/

namespace Quarks.Up.Targets.Electric

open Real Quarks.Core.Types.Electric

/-- **UP-E1, UP-O2, UP-T03 (finite superposition).** For every finite superposition of fixed-end modes the
full-period average of the cosine moment is `⟨J[w_k]⟩ = −J_k/2`, `J_k` the modal circulation of mode `k`
(zero if absent). `III-up.md` section III-09, "The Fourier transform of the whole on the electric
interval", equation (UP-E1). Certified upstream as `Patterns.Analysis.Spectra.signed_cosine_readout`. -/
def signed_cosine_readout_goal : Prop :=
  ∀ (α v L : ℝ), 0 < L → 0 < v → ∀ (S : Finset ℕ), (∀ n ∈ S, 0 < n) →
    ∀ (a₁ a₂ d₁ d₂ : ℕ → ℝ) (k : ℕ), 0 < k →
      periodAverage v L (weightedCirculation S a₁ a₂ d₁ d₂ α v L k) =
        -(if k ∈ S then modalJ a₁ a₂ d₁ d₂ α v L k else 0) / 2

/-- **UP-E1 (finite-energy domain).** The same identity for every finite-energy modal datum, the moment
written as the double series of mode pairs. `III-up.md` section III-09 ("For a general finite-energy wave
they follow by the energy-norm convergence"). Upstream goal
`Patterns.Analysis.Targets.signed_cosine_readout_finite_energy_goal`, closed provisionally by
`Pilot.Closed.signed_cosine_readout_finite_energy_goal_closed`. -/
def signed_cosine_readout_finite_energy_goal : Prop :=
  ∀ (α v L : ℝ), 0 < L → 0 < v → ∀ (a₁ a₂ d₁ d₂ : ℕ → ℝ),
    Summable (fun n : ℕ => ((n:ℝ) * π * v / L) ^ 2 * (a₁ n ^ 2 + a₂ n ^ 2 + d₁ n ^ 2 + d₂ n ^ 2)) →
    ∀ k : ℕ, 0 < k →
    let c : ℕ → ℕ → ℝ := fun n m => ∫ ξ in (0:ℝ)..L,
      cos (2 * k * π * ξ / L) * (sin (n * π / L * ξ) * sin (m * π / L * ξ))
    let M : ℝ → ℝ := fun τ => α * ∑' n : ℕ, ∑' m : ℕ,
      c n m * (Xc a₁ d₁ v L n τ * Vc a₂ d₂ v L m τ - Xc a₂ d₂ v L n τ * Vc a₁ d₁ v L m τ)
    periodAverage v L M = -(modalJ a₁ a₂ d₁ d₂ α v L k) / 2

/-- **UP-E1, its resummed form.** The period average of the circulation density of a finite superposition
is `⟨ρ_J(ξ)⟩ = (1/L) Σ_n J_n (1 − cos(2nπξ/L))`. `III-up.md` section III-09, equation (UP-E1), second
identity. -/
def averaged_density_goal : Prop :=
  ∀ (α v L : ℝ), 0 < L → 0 < v → ∀ (S : Finset ℕ), (∀ n ∈ S, 0 < n) →
    ∀ (a₁ a₂ d₁ d₂ : ℕ → ℝ) (ξ : ℝ),
      periodAverage v L (density S a₁ a₂ d₁ d₂ α v L ξ) =
        1 / L * ∑ n ∈ S, modalJ a₁ a₂ d₁ d₂ α v L n * (1 - cos (2 * n * π * ξ / L))

/-- **UP-O1, UP-E2's premise, additivity.** At every clock reading the circulation of a finite superposition is
the sum of its modal circulations, `α ∫₀ᴸ ε(u, u̇) dξ = Σ_n J_n`: shares in distinct modes add without cross
terms. `III-up.md` sections III-09 (`J_n = μ ε(X_n, Ẋ_n)`), III-14 ("In each of these cases the circulations
add exactly") and III-33 (UP-V1, "adds without cross terms in distinct modes"). -/
def modal_additivity_goal : Prop :=
  ∀ (α v L : ℝ), 0 < L → ∀ (S : Finset ℕ), (∀ n ∈ S, 0 < n) → ∀ (a₁ a₂ d₁ d₂ : ℕ → ℝ) (τ : ℝ),
    α * ∫ ξ in (0:ℝ)..L,
        (wave S a₁ d₁ v L τ ξ * waveDot S a₂ d₂ v L τ ξ - wave S a₂ d₂ v L τ ξ * waveDot S a₁ d₁ v L τ ξ) =
      ∑ n ∈ S, modalJ a₁ a₂ d₁ d₂ α v L n

/-- **UP-O1, persistence.** In free evolution each mode's circulation `ε(X_n, Ẋ_n)` and energy are constant.
`III-up.md` section III-09, "Persistence, perturbation and what the closing protects". -/
def modal_persistence_goal : Prop :=
  ∀ (v L : ℝ) (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ) (τ : ℝ),
    Xc a₁ d₁ v L n τ * Vc a₂ d₂ v L n τ - Xc a₂ d₂ v L n τ * Vc a₁ d₁ v L n τ =
      Xc a₁ d₁ v L n 0 * Vc a₂ d₂ v L n 0 - Xc a₂ d₂ v L n 0 * Vc a₁ d₁ v L n 0 ∧
    Vc a₁ d₁ v L n τ ^ 2 + Vc a₂ d₂ v L n τ ^ 2 + om v L n ^ 2 * (Xc a₁ d₁ v L n τ ^ 2 + Xc a₂ d₂ v L n τ ^ 2) =
      Vc a₁ d₁ v L n 0 ^ 2 + Vc a₂ d₂ v L n 0 ^ 2 + om v L n ^ 2 * (Xc a₁ d₁ v L n 0 ^ 2 + Xc a₂ d₂ v L n 0 ^ 2)

/-- **UP-O1, circle readings.** A circular component in mode `n ≥ 1` carrying circulation `J` reads
`J_n = J` and `E_n = n|J|` (model units) at every clock reading. `III-up.md` sections III-09 and III-22
("Positive circle in mode `n`, `J_n = +2/3 s_*`, `E_n = 2/3 n ω₁ s_*`"). -/
def circle_readings_goal : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (J φ τ : ℝ),
    modeJ 1 (circX n J φ τ) (circV n J φ τ) = J ∧ modeE 1 n (circX n J φ τ) (circV n J φ τ) = n * |J|

/-- **UP-O1, the thirds proton.** Circular sine modes `n = 1, 2, 3`, circulations `(2/3, 2/3, −1/3)`, phases
`(0, π/2, π)`: at every clock reading `J_n = (2/3, 2/3, −1/3)`, `E_n = (2/3, 4/3, 1)`, `J_Q = 1`,
`I = Σ E_n/ω_n = 5/3`, `E_Q = 3`. `III-up.md` section III-09, "The seven waves of the prepared proton". -/
def thirds_proton_goal : Prop :=
  ∀ τ : ℝ,
    let J₁ := modeJ 1 (circX 1 (2/3) 0 τ) (circV 1 (2/3) 0 τ)
    let J₂ := modeJ 1 (circX 2 (2/3) (π/2) τ) (circV 2 (2/3) (π/2) τ)
    let J₃ := modeJ 1 (circX 3 (-1/3) π τ) (circV 3 (-1/3) π τ)
    let E₁ := modeE 1 1 (circX 1 (2/3) 0 τ) (circV 1 (2/3) 0 τ)
    let E₂ := modeE 1 2 (circX 2 (2/3) (π/2) τ) (circV 2 (2/3) (π/2) τ)
    let E₃ := modeE 1 3 (circX 3 (-1/3) π τ) (circV 3 (-1/3) π τ)
    J₁ = 2/3 ∧ J₂ = 2/3 ∧ J₃ = -1/3 ∧ E₁ = 2/3 ∧ E₂ = 4/3 ∧ E₃ = 1 ∧
    J₁ + J₂ + J₃ = 1 ∧ E₁ / 1 + E₂ / 2 + E₃ / 3 = 5/3 ∧ E₁ + E₂ + E₃ = 3

/-- **Q-09, the mode energy bound.** `E_n ≥ ω_n |J_n|` for every mode, with equality on circles; summed mode
by mode it gives `E_Q ≥ ω₁ Σ_i n_i |c_i|`. `III-up.md` section III-09, "Least energy of a share list";
manuscript section 2.1, equation (1). -/
def mode_energy_bound_goal : Prop :=
  ∀ (μ ω : ℝ) (X V : ℝ × ℝ), 0 ≤ μ → 0 ≤ ω → ω * |modeJ μ X V| ≤ modeE μ ω X V

/-- The least placement energy `m` of a share list `c` over distinct modes `≥ 1`, in units `ω₁ s_*`:
every injective placement `f` costs at least `m = Σ_i f(i)|c_i|`, and some placement costs exactly `m`.
`III-up.md` section III-09, "Least energy of a share list". -/
def least_energy_goal (c : List ℝ) (m : ℝ) : Prop :=
  (∀ f : Fin c.length → ℕ, Function.Injective f → (∀ i, 1 ≤ f i) →
      m ≤ ∑ i, (f i : ℝ) * |c.get i|) ∧
    ∃ f : Fin c.length → ℕ, Function.Injective f ∧ (∀ i, 1 ≤ f i) ∧ ∑ i, (f i : ℝ) * |c.get i| = m

/-- **UP-O7, least energies.** The thirds proton `3`, the halves `3/2`, the single circle `1`, the thirds
neutron `7/3`, the `π⁺` `4/3`, the `Δ⁺⁺` `4`, and the deuteron as six shares on one interval `9`, in units
`ω₁ s_*`. `III-up.md` sections III-09 ("The least-energy proton electric wave has no fractional share")
and III-16a; the program, block 5. -/
def least_energies_goal : Prop :=
  least_energy_goal [2/3, 2/3, -1/3] 3 ∧ least_energy_goal [1/2, 1/2] (3/2) ∧ least_energy_goal [1] 1 ∧
    least_energy_goal [2/3, -1/3, -1/3] (7/3) ∧ least_energy_goal [2/3, 1/3] (4/3) ∧
    least_energy_goal [2/3, 2/3, 2/3] 4 ∧ least_energy_goal [2/3, 2/3, -1/3, 2/3, -1/3, -1/3] 9

/-- **The least-energy whole has no fractional share.** For modal circulations `J_n` (units `s_*`) in distinct
modes `n ≥ 1` with a nonzero integer total, the mode-energy floor `Σ_n n|J_n|` (units `ω₁s_*`, with
`mode_energy_bound_goal` the least energy `E_Q`) is at least `1`, and equals `1` only for one unit circle in
mode `1`: "the single circle `ω₁s_*` ... is the least energy over all returning waves with nonzero charge";
"The least-energy proton electric wave has no fractional share." `III-up.md` section III-09, "Least energy of
a share list"; section III-33, UP-V1. -/
def least_energy_whole_goal : Prop :=
  ∀ (S : Finset ℕ) (J : ℕ → ℝ), (∀ n ∈ S, 0 < n) → (∃ m : ℤ, m ≠ 0 ∧ ∑ n ∈ S, J n = m) →
    1 ≤ ∑ n ∈ S, (n : ℝ) * |J n| ∧
      (∑ n ∈ S, (n : ℝ) * |J n| = 1 → ∀ n ∈ S, J n ≠ 0 → n = 1 ∧ |J n| = 1)

/-- **The share family `u_δ`.** For every real `δ` the circulations `(2/3 + δ, 2/3, −1/3 − δ)` total `1`, the
whole returns (`e^{2πiJ_Q} = 1`) and `∂J₁/∂δ = 1`; and any continuous family of admitted preparations has
constant `J_Q` (a continuous function with values in `sℤ` on a connected set of labels is constant). The
value `2/3` of an up share is a preparation datum. `III-up.md` section III-09, "The share is not protected
by the closing". -/
def share_family_goal : Prop :=
  (∀ δ : ℝ, (2/3 + δ) + 2/3 + (-1/3 - δ) = (1:ℝ) ∧
      returnMultiplier ((2/3 + δ) + 2/3 + (-1/3 - δ)) 1 = 1 ∧
      HasDerivAt (fun x : ℝ => 2/3 + x) 1 δ) ∧
    ∀ (s : ℝ), 0 < s → ∀ (J : ℝ → ℝ), Continuous J → (∀ t, returnMultiplier (J t) s = 1) →
      ∀ t u, J t = J u

/-- **The share range.** If one mode carries `j` with `|j| ≤ I₁` and the rest carry `r` with `|r| ≤ I_r`,
then `(J_Q − I)/2 ≤ j ≤ (J_Q + I)/2` with `J_Q = j + r`, `I = I₁ + I_r`. `III-up.md` section III-14, the
electric row; manuscript section 2.1, equation (3). -/
def share_range_goal : Prop :=
  ∀ (j r I₁ Iᵣ : ℝ), |j| ≤ I₁ → |r| ≤ Iᵣ →
    ((j + r) - (I₁ + Iᵣ)) / 2 ≤ j ∧ j ≤ ((j + r) + (I₁ + Iᵣ)) / 2

/-- **UP-T02 return factors.** A separated up `J = 2/3 s_*` has return multiplier
`e^{4πi/3} = −1/2 − (√3/2)i ≠ 1`, a separated anti-up `e^{−4πi/3} = −1/2 + (√3/2)i ≠ 1`, and the whole proton
`J_Q = s_*` returns. `III-up.md` section III-14, the electric row; the program, block 1. -/
def separated_return_goal : Prop :=
  returnMultiplier (2/3) 1 = ⟨-1/2, -(√3/2)⟩ ∧ returnMultiplier (2/3) 1 ≠ 1 ∧
    returnMultiplier (-2/3) 1 = ⟨-1/2, √3/2⟩ ∧ returnMultiplier (-2/3) 1 ≠ 1 ∧
    returnMultiplier 1 1 = 1

/-- **UP-T02, UP-O4 (conditional on CU-P11).** A wave whose circulation is a third-integer but not an integer
multiple of `s` is not a complete product. The closure assumes `Quarks.Core.H.CU_P11 complete J s`
(claims.json). `III-up.md` section III-14, "A separated up as a complete packet" and its end state. -/
def fractional_product_excluded_goal (complete : Prop) (J s : ℝ) : Prop :=
  0 < s → (∃ m : ℤ, 3 * J = m * s) → (¬ ∃ m : ℤ, J = m * s) → ¬ complete

/-- **The two-axis, two-epoch probe inverse.** Work rates `P_a(τ) = f₀ L Ẋ_{n,a}(τ)/2` of the registered
sine-profile probe on the two value axes at `τ₀` and a quarter modal period later recover `X_n(τ₀)`,
`Ẋ_n(τ₀)` and `J_n = μ ε(X_n, Ẋ_n)`, without the tag. `III-up.md` section III-09, "The resolving
operation"; plan card QS-03 ("The probe's two-axis, two-epoch inverse is derived in the appendix and is
proved here"). -/
def probe_inverse_goal : Prop :=
  ∀ (α v L f₀ : ℝ), 0 < L → 0 < v → f₀ ≠ 0 → ∀ (a₁ a₂ d₁ d₂ : ℕ → ℝ) (n : ℕ), 0 < n → ∀ τ₀ : ℝ,
    let ω := om v L n
    let q := τ₀ + π / (2 * ω)
    let P₁ : ℝ → ℝ := fun τ => probeRate f₀ L (Vc a₁ d₁ v L n τ)
    let P₂ : ℝ → ℝ := fun τ => probeRate f₀ L (Vc a₂ d₂ v L n τ)
    Xc a₁ d₁ v L n τ₀ = -(2 * P₁ q / (f₀ * L * ω)) ∧ Xc a₂ d₂ v L n τ₀ = -(2 * P₂ q / (f₀ * L * ω)) ∧
      Vc a₁ d₁ v L n τ₀ = 2 * P₁ τ₀ / (f₀ * L) ∧ Vc a₂ d₂ v L n τ₀ = 2 * P₂ τ₀ / (f₀ * L) ∧
      modalJ a₁ a₂ d₁ d₂ α v L n =
        α * L / 2 * (4 / ((f₀ * L) ^ 2 * ω)) * (P₂ q * P₁ τ₀ - P₁ q * P₂ τ₀)

/-- **UP-T03, the three proton spectra.** The modal readout `−2⟨J[w_k]⟩`, `k = 1, …, 4`, of the thirds
preparation returns `(2/3, 2/3, −1/3, 0)`, of the halves `(1/2, 1/2, 0, 0)` and of the single circle
`(1, 0, 0, 0)` (model units). The whole charge is the same; the spectra differ in each of the first three
harmonics. `III-up.md` sections III-09 and III-22; the program, block 2. -/
def proton_spectra_goal : Prop :=
  let rd : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) → Finset ℕ → ℕ → ℝ := fun P S k =>
    -2 * periodAverage 1 π (weightedCirculation S P.1 P.2.1 P.2.2.1 P.2.2.2 (2 / π) 1 π k)
  let p3 := prepData [(1, 2/3, 0), (2, 2/3, π/2), (3, -1/3, π)]
  let p2 := prepData [(1, 1/2, 0), (2, 1/2, 0)]
  let p1 := prepData [(1, 1, 0)]
  (rd p3 {1, 2, 3} 1 = 2/3 ∧ rd p3 {1, 2, 3} 2 = 2/3 ∧ rd p3 {1, 2, 3} 3 = -1/3 ∧ rd p3 {1, 2, 3} 4 = 0) ∧
    (rd p2 {1, 2} 1 = 1/2 ∧ rd p2 {1, 2} 2 = 1/2 ∧ rd p2 {1, 2} 3 = 0 ∧ rd p2 {1, 2} 4 = 0) ∧
    (rd p1 {1} 1 = 1 ∧ rd p1 {1} 2 = 0 ∧ rd p1 {1} 3 = 0 ∧ rd p1 {1} 4 = 0)

/-- **UP-O2, the other three wholes' spectra.** The modal readout of the thirds neutron returns
`(2/3, −1/3, −1/3, 0)`, of the `Δ⁺⁺` `(2/3, 2/3, 2/3, 0)` and of the antiproton (the reflected thirds proton)
`(−2/3, −2/3, 1/3, 0)` (model units, phases `(0, π/2, π)`). `III-up.md` section III-09 and section 7
("(UP-E1) proved and recovered numerically for six wholes"); the program, block 2. -/
def wholes_spectra_goal : Prop :=
  let rd : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) → ℕ → ℝ := fun P k =>
    -2 * periodAverage 1 π (weightedCirculation {1, 2, 3} P.1 P.2.1 P.2.2.1 P.2.2.2 (2 / π) 1 π k)
  let n3 := prepData [(1, 2/3, 0), (2, -1/3, π/2), (3, -1/3, π)]
  let d3 := prepData [(1, 2/3, 0), (2, 2/3, π/2), (3, 2/3, π)]
  let pb := prepData [(1, -2/3, 0), (2, -2/3, π/2), (3, 1/3, π)]
  (rd n3 1 = 2/3 ∧ rd n3 2 = -1/3 ∧ rd n3 3 = -1/3 ∧ rd n3 4 = 0) ∧
    (rd d3 1 = 2/3 ∧ rd d3 2 = 2/3 ∧ rd d3 3 = 2/3 ∧ rd d3 4 = 0) ∧
    (rd pb 1 = -2/3 ∧ rd pb 2 = -2/3 ∧ rd pb 3 = 1/3 ∧ rd pb 4 = 0)

/-- **UP-O3, the electric factor of the reversal.** The value-plane reflection `D` reverses every
circulation, preserves every norm and every mode energy, and squares to the identity; on a circular component it reverses the
sense at the same radius. `III-up.md` section III-22, "The reversal, applied twice";
`III-antimatter.md` III-AM, equation (15). -/
def reflection_goal : Prop :=
  (∀ X V : ℝ × ℝ, eps (reflect X) (reflect V) = -eps X V ∧ nsq (reflect X) = nsq X ∧
      reflect (reflect X) = X) ∧
    (∀ (μ ω : ℝ) (X V : ℝ × ℝ), modeE μ ω (reflect X) (reflect V) = modeE μ ω X V) ∧
    ∀ (n : ℕ) (J φ τ : ℝ), reflect (circX n J φ τ) = circX n (-J) φ τ ∧
      reflect (circV n J φ τ) = circV n (-J) φ τ

/-- **III-29, same-mode coherent shares and cancellation.** Two same-sense up circles in mode 1 with relative
phase `φ` give `J = E = (2/3)(2 + 2 cos φ)`; an up and a reversed up in one mode give `J = 0`,
`E = 4/3` for every phase; `u + (−u)` gives `J = E = 0`; a linear wave of action `4/3` gives `J = 0`,
`E = 4/3`. `III-up.md` sections III-12 ("Cancellation and energy") and III-29; the program, block 3. -/
def same_mode_goal : Prop :=
  (∀ φ τ : ℝ,
      modeJ 1 (vadd (circX 1 (2/3) 0 τ) (circX 1 (2/3) φ τ)) (vadd (circV 1 (2/3) 0 τ) (circV 1 (2/3) φ τ)) =
        2/3 * (2 + 2 * cos φ) ∧
      modeE 1 1 (vadd (circX 1 (2/3) 0 τ) (circX 1 (2/3) φ τ)) (vadd (circV 1 (2/3) 0 τ) (circV 1 (2/3) φ τ)) =
        2/3 * (2 + 2 * cos φ)) ∧
    (∀ φ τ : ℝ,
      modeJ 1 (vadd (circX 1 (2/3) 0 τ) (circX 1 (-2/3) φ τ)) (vadd (circV 1 (2/3) 0 τ) (circV 1 (-2/3) φ τ)) = 0 ∧
      modeE 1 1 (vadd (circX 1 (2/3) 0 τ) (circX 1 (-2/3) φ τ)) (vadd (circV 1 (2/3) 0 τ) (circV 1 (-2/3) φ τ)) =
        4/3) ∧
    (∀ τ : ℝ,
      modeJ 1 (vadd (circX 1 (2/3) 0 τ) (circX 1 (2/3) π τ)) (vadd (circV 1 (2/3) 0 τ) (circV 1 (2/3) π τ)) = 0 ∧
      modeE 1 1 (vadd (circX 1 (2/3) 0 τ) (circX 1 (2/3) π τ)) (vadd (circV 1 (2/3) 0 τ) (circV 1 (2/3) π τ)) = 0) ∧
    ∀ φ ax τ : ℝ, modeJ 1 (lineX 1 (4/3) φ ax τ) (lineV 1 (4/3) φ ax τ) = 0 ∧
      modeE 1 1 (lineX 1 (4/3) φ ax τ) (lineV 1 (4/3) φ ax τ) = 4/3

end Quarks.Up.Targets.Electric
