import Mathlib
import Quarks.Core.Types
import Quarks.Core.Evidence
import Quarks.Up.Targets.Electric

/-!
# Quarks.Up.Targets.Wholes (QS-02B): the up preparation inside its tagged wholes

**Uncertified goals.** Proposition definitions frozen in `quarks/reports/claims.json`; QS-10A concludes each
by name, taking the space results only through the certified exports of QS-03 to QS-09 (contract
`space_atoms_only_through`). The hadrons enter only as observed wholes, by their roster keys.

Inputs and labels: the roster charges are OBSERVED as reported and its classifications IMPORT (BNC-E01);
the BN-E15 dictionary readings `(2/3, 1/3)` and `(−1/3, 1/3)` are IMPORT, comparison only, and a statement
on the dictionary names it as its input; the CE owner table is DERIVED on the UNTRACED CE worked
preparation; the kinematic receipts use RP premise 2 (held by the author, IMPORT where named) and IMPORT
evaluated rest energies. Conditions named in `claims.json` (COND): steps that use BN in place of
II-unification are conditional on II-unification.
-/

namespace Quarks.Up.Targets.Wholes

open Real Quarks.Core.Types.Common Quarks.Core.Evidence

/-- **UP-T01, UP-O8.** The residual `D_h = 2Q − 2I₃ − B − S − C − B'` vanishes on every whole of the classified
roster (41 members; the 17 rows with up content of `III-up.md` section III-21 among them). `III-up.md`
sections III-21 and III-33; `III-hadrons.md`, III-H equation (1). -/
def roster_residual_goal : Prop :=
  ∀ w : Whole,
    2 * Row.rosterQ w - Row.roster2I3 w - Row.rosterB w - Row.rosterS w - Row.rosterC w - Row.rosterBp w = 0

/-- **The read-back.** BN-E15's counts `u = Q + B`, `d = 2B − Q` reproduce `3Q = 2u − d` and `3B = u + d` for
every `(Q, B)`: they are solved from the same two numbers they reproduce (IMPORT dictionary, comparison
only); for `p`, `n`, `π⁺` they are `(2, 1)`, `(1, 2)`, `(1, −1)`. `III-up.md` section III-21, "Reading the
table". -/
def readback_goal : Prop :=
  (∀ Q B : ℚ, 3 * Q = 2 * (Q + B) - (2 * B - Q) ∧ 3 * B = (Q + B) + (2 * B - Q)) ∧
    ((Row.rosterQ .H01a + Row.rosterB .H01a, 2 * Row.rosterB .H01a - Row.rosterQ .H01a) = ((2 : ℤ), (1 : ℤ)) ∧
      (Row.rosterQ .H01b + Row.rosterB .H01b, 2 * Row.rosterB .H01b - Row.rosterQ .H01b) = ((1 : ℤ), (2 : ℤ)) ∧
      (Row.rosterQ .H15a + Row.rosterB .H15a, 2 * Row.rosterB .H15a - Row.rosterQ .H15a) = ((1 : ℤ), (-1 : ℤ)))

/-- **The comparison entries' residual.** `2(2/3 − 1/2) − 1/3 = 0` and `2(−2/3 + 1/2) + 1/3 = 0`: a property of the
assigned values (BNC-E02, IMPORT, comparison only), not a whole-hadron observation. `III-up.md` section
III-21. -/
def comparison_residual_goal : Prop :=
  (2 : ℚ) * (2/3 - 1/2) - 1/3 = 0 ∧ (2 : ℚ) * (-2/3 + 1/2) + 1/3 = 0

/-- **UP-E2, UP-T10, UP-O4.** For a collection of `n_u` up-type, `n_d` down-type, `n_ū` anti-up-type and
`n_d̄` anti-down-type shares with BN-E15's readings, `Q + B = n_u − n_ū ∈ ℤ`, so `e^{2πiQ} = e^{−2πiB}` and
`Q ∈ ℤ ⟺ B ∈ ℤ`. DERIVED finite arithmetic on the IMPORT dictionary. `III-up.md` section III-14,
"The electric closing and the baryon count", equation (UP-E2). -/
def triality_goal : Prop :=
  ∀ nu nd nub ndb : ℕ,
    let Q : ℚ := (2 * (nu : ℚ) - nd - 2 * nub + ndb) / 3
    let B : ℚ := ((nu : ℚ) + nd - nub - ndb) / 3
    Q + B = (nu : ℚ) - nub ∧ ((∃ m : ℤ, Q = m) ↔ (∃ m : ℤ, B = m)) ∧
      Complex.exp (2 * π * Complex.I * ((Q : ℝ) : ℂ)) = Complex.exp (-(2 * π * Complex.I * ((B : ℝ) : ℂ)))

/-- **UP-E2, the 256 finite cases.** On every collection with up to three shares of each kind, the integrality
of `3Q` over `3` agrees with that of `3B` over `3`, and `3Q + 3B = 3(n_u − n_ū)`. `III-up.md` section III-14;
the program, block 4. -/
def triality_finite_goal : Prop :=
  ∀ nu nd nub ndb : Fin 4,
    let q : ℤ := 2 * (nu : ℤ) - nd - 2 * nub + ndb
    let b : ℤ := (nu : ℤ) + nd - nub - ndb
    (q % 3 = 0 ↔ b % 3 = 0) ∧ q + b = 3 * ((nu : ℤ) - nub)

/-- **UP-T10, UP-O4 (conditional on CU-P11 and the IMPORT dictionary).** A collection with dictionary readings
whose baryon count is not an integer is not admitted as a complete product. The closure assumes
`Quarks.Core.H.CU_P11 complete (Q s) s` with `Q` the collection's dictionary charge and the dictionary
`Quarks.Core.H.BN_E15` (claims.json). `III-up.md` section III-14, end state. -/
def fractional_collection_excluded_goal (complete : Prop) (nu nd nub ndb : ℕ) (s : ℝ) : Prop :=
  0 < s → (¬ ∃ m : ℤ, (((nu : ℚ) + nd - nub - ndb) / 3) = m) → ¬ complete

/-- **The line assignment.** On UP-N1's line assignment the colour trial count of `p` and `n` (three quark lines
of `1/3`) is `1`, of `π⁺` (a quark line and an antiquark line in one band) `0`, and of `p̄` (three antiquark
lines) `−1`, equal to their classified `B`. `III-up.md` section III-33, "Signed baryon count", conditional
on CC-P05 and UP-N1. -/
def line_assignment_goal : Prop :=
  (1/3 + 1/3 + 1/3 : ℚ) = Row.rosterB .H01a ∧ (1/3 + 1/3 + 1/3 : ℚ) = Row.rosterB .H01b ∧
    (1/3 + -1/3 : ℚ) = Row.rosterB .H15a ∧ (-1/3 - 1/3 - 1/3 : ℚ) = Row.rosterB .H14

/-- **UP-O7, the decisive distinction.** For one modal measurement on a tagged whole the thirds dictionary,
AS's assignment (1) and the least-energy single circle predict, for `p`, `(2/3, 2/3, −1/3)`,
`(1/2, 1/2, 0)`, `(1, 0, 0)`; for `n`, `(2/3, −1/3, −1/3)`, `(−1/2, 1/2, 0)`, `(0, 0, 0)`; for `π⁺`,
`(2/3, 1/3, 0)`, `(1, 0, 0)`, `(1, 0, 0)`; for `p̄`, the negatives of `p`'s. Each total is the whole's
reported charge; the three predictions are pairwise distinct for `p`, `n`, `p̄`, and AS's and the circle's
coincide for `π⁺`. `III-up.md` section III-22, "Independent identification: the decisive distinction". -/
def decisive_predictions_goal : Prop :=
  let t : Fin 3 → ℚ → ℚ → ℚ → ℚ := fun i x y z => ![x, y, z] i
  (∑ i, t i (2/3) (2/3) (-1/3) = Row.rosterQ .H01a ∧ ∑ i, t i (1/2) (1/2) 0 = Row.rosterQ .H01a ∧
      ∑ i, t i 1 0 0 = Row.rosterQ .H01a) ∧
    (∑ i, t i (2/3) (-1/3) (-1/3) = Row.rosterQ .H01b ∧ ∑ i, t i (-1/2) (1/2) 0 = Row.rosterQ .H01b ∧
      ∑ i, t i 0 0 0 = Row.rosterQ .H01b) ∧
    (∑ i, t i (2/3) (1/3) 0 = Row.rosterQ .H15a ∧ ∑ i, t i 1 0 0 = Row.rosterQ .H15a) ∧
    (∑ i, t i (-2/3) (-2/3) (1/3) = Row.rosterQ .H14 ∧ ∑ i, t i (-1/2) (-1/2) 0 = Row.rosterQ .H14 ∧
      ∑ i, t i (-1) 0 0 = Row.rosterQ .H14) ∧
    (![(2:ℚ)/3, 2/3, -1/3] ≠ ![1/2, 1/2, 0] ∧ ![(2:ℚ)/3, 2/3, -1/3] ≠ ![1, 0, 0] ∧
      ![(1:ℚ)/2, 1/2, 0] ≠ ![1, 0, 0]) ∧
    (![(2:ℚ)/3, -1/3, -1/3] ≠ ![-1/2, 1/2, 0] ∧ ![(2:ℚ)/3, -1/3, -1/3] ≠ ![0, 0, 0] ∧
      ![(-1:ℚ)/2, 1/2, 0] ≠ ![0, 0, 0])

/-- **III-15, the local event (CE).** The analyser accumulates overlap action at
`W = Γ(9Q_s/2 + Q_s/4) = (19/4)ΓQ_s`, so `τ_* − τ₀ = 4/(19Γ)`; the shares are `p_± = 3/4, 1/4`; with
`Q_s = 0` and `S = 0` (the `π⁺`, III-20) `W = 0` and the threshold is never reached. `III-up.md` sections
III-15 and III-20. -/
def ce_event_goal : Prop :=
  (∀ Γ Q : ℝ, 0 < Γ → 0 < Q →
      Γ * (9/2 * Q + Q/4) = 19/4 * Γ * Q ∧ Q / (19/4 * Γ * Q) = 4 / (19 * Γ) ∧
      1/2 + (Q/4) / Q = 3/4 ∧ 1/2 - (Q/4) / Q = 1/4) ∧
    ∀ Γ : ℝ, Γ * (9/2 * 0 + 0) = 0

/-- **III-15, the up shares as spectators of the CE event.** Where the electric map of the event on branch
`σ = ±` is the identity on the whole's modal data (OPL-0007's identity on an unaffected input, for the
uncoupled electric spectator), every modal circulation and energy is unchanged on both branches: the up
shares `2/3, 2/3` and the down share `−1/3` are returned on their interval at the common time. `III-up.md`
section III-15, the electric row ("identity: `(u⁺, π⁺)_σ = (u⁻, π⁻)` at every `ξ`"); conditional on
I03-TIME, I03-SPACE, the CE worked preparation, UP-N2 and uncoupled spectators. -/
def ce_spectator_goal : Prop :=
  ∀ (elecMap : Bool → (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)),
    (∀ σ, elecMap σ = id) → ∀ (σ : Bool) (X V : ℕ → ℝ × ℝ) (n : ℕ) (μ ω : ℝ),
      Quarks.Core.Types.Electric.modeJ μ ((elecMap σ (X, V)).1 n) ((elecMap σ (X, V)).2 n) =
          Quarks.Core.Types.Electric.modeJ μ (X n) (V n) ∧
        Quarks.Core.Types.Electric.modeE μ ω ((elecMap σ (X, V)).1 n) ((elecMap σ (X, V)).2 n) =
          Quarks.Core.Types.Electric.modeE μ ω (X n) (V n)

/-- **III-21, the neutrality inference (conditional on CU-P11).** On the common lattice a finite bound
`|q_p + q_e| < e` on two sector integers gives exactly `m_p + m_e = 0`. `III-up.md` section III-21,
"Neutrality". -/
def neutrality_lattice_goal : Prop :=
  ∀ (mp me : ℤ) (Δ : ℝ), 0 < Δ → |((mp + me : ℤ) : ℝ) * Δ| < Δ → mp + me = 0

/-- **III-21, BNC-T11c's multiplet tests.** On the roster families with up content, neighbouring members
differ by one unit of charge and of `I₃` (two units of `2I₃`), and the mean charge gives the offset
`2Q̄ − H_f = B`: `(p, n)` with `Q̄ = 1/2`, the `Δ` quartet with `Q̄ = 1/2`, the pions with `Q̄ = 0`.
`III-up.md` section III-21 (BNC-T11c); `III-hadrons.md` section III-H. -/
def multiplet_goal : Prop :=
  (Row.rosterQ .H01a - Row.rosterQ .H01b = 1 ∧ Row.roster2I3 .H01a - Row.roster2I3 .H01b = 2 ∧
      (2 : ℚ) * ((Row.rosterQ .H01a + Row.rosterQ .H01b : ℤ) / 2) -
        (Row.rosterS .H01a + Row.rosterC .H01a + Row.rosterBp .H01a : ℤ) = Row.rosterB .H01a) ∧
    (Row.rosterQ .H06a - Row.rosterQ .H06b = 1 ∧ Row.rosterQ .H06b - Row.rosterQ .H06c = 1 ∧
      Row.rosterQ .H06c - Row.rosterQ .H06d = 1 ∧ Row.roster2I3 .H06a - Row.roster2I3 .H06b = 2 ∧
      Row.roster2I3 .H06b - Row.roster2I3 .H06c = 2 ∧ Row.roster2I3 .H06c - Row.roster2I3 .H06d = 2 ∧
      (2 : ℚ) * ((Row.rosterQ .H06a + Row.rosterQ .H06b + Row.rosterQ .H06c + Row.rosterQ .H06d : ℤ) / 4) -
        (Row.rosterS .H06a + Row.rosterC .H06a + Row.rosterBp .H06a : ℤ) = Row.rosterB .H06a) ∧
    (Row.rosterQ .H15a - Row.rosterQ .H15b = 1 ∧ Row.rosterQ .H15b - Row.rosterQ .H15c = 1 ∧
      Row.roster2I3 .H15a - Row.roster2I3 .H15b = 2 ∧ Row.roster2I3 .H15b - Row.roster2I3 .H15c = 2 ∧
      (2 : ℚ) * ((Row.rosterQ .H15a + Row.rosterQ .H15b + Row.rosterQ .H15c : ℤ) / 3) -
        (Row.rosterS .H15a + Row.rosterC .H15a + Row.rosterBp .H15a : ℤ) = Row.rosterB .H15a)

/-- **III-16a, the capture's balances.** `p + n → d + γ`: `Q: 1 + 0 = 1`, `B: 1 + 1 = 2`, the colour trial count
on the line assignment `1 + 1 = 2`, the dictionary counts `(2, 1) + (1, 2) = (3, 3)`; the deuteron's evaluated
`j = 1` with `B = 2` has `(−1)^{2j} = (−1)^B`, and on the single-sector spectrum `ℓ = |k| + 2r = 2` exactly when
`(k, r)` is `(2, 0)`, `(−2, 0)` or `(0, 1)`, each with `k ≡ B (mod 2)` and `j ≥ |k|/2`. `III-up.md` section
III-16a. -/
def capture_balances_goal : Prop :=
  Row.rosterQ .H01a + Row.rosterQ .H01b = 1 ∧ Row.rosterB .H01a + Row.rosterB .H01b = 2 ∧
    (1 : ℚ) + 1 = 2 ∧ ((2 : ℤ) + 1, (1 : ℤ) + 2) = (3, 3) ∧ (-1 : ℤ) ^ 2 = (-1) ^ 2 ∧
    (∀ (k : ℤ) (r : ℕ), k.natAbs + 2 * r = 2 ↔ (k = 2 ∧ r = 0) ∨ (k = -2 ∧ r = 0) ∨ (k = 0 ∧ r = 1)) ∧
    ∀ k ∈ ({2, -2, 0} : Finset ℤ), k ≡ 2 [ZMOD 2] ∧ k.natAbs ≤ 2

/-- **III-15, III-18, the owner totals.** In units `ΓQ_s` the CE owners (spin wave with its interaction, top,
oscillator, pointer) total `27/4` before (`21/4, 1/4, 1, 1/4`) and after on both branches
(`5, 1/4, 3/2, 0` and `6, 1/4, 1/2, 0`). `III-up.md` section III-15; the program, block 12. -/
def owner_totals_goal : Prop :=
  (21/4 + 1/4 + 1 + 1/4 : ℚ) = 27/4 ∧ (5 + 1/4 + 3/2 + 0 : ℚ) = 27/4 ∧ (6 + 1/4 + 1/2 + 0 : ℚ) = 27/4

/-- **UP-T09, the electric branch residuals.** `D_ℓ = Σ_out J⁺ − Σ_in J⁻` is `0` on the classified branch of
`n → p e⁻ ν̄_e` (hadron `+1`, electron `−1`, antineutrino `0`) and `+1` with the electron omitted, in units
`s_*`. `III-up.md` sections III-01 and III-13; the program, block 9. -/
def branch_residual_goal : Prop := ((1 : ℤ) + (-1) + 0) - 0 = 0 ∧ ((1 : ℤ) + 0) - 0 = 1

/-- **III-16b, the shared label.** Drawing the hadron's change and the lepton creation independently from their
marginals would give the two unbalanced tuples `2p(1 − p) > 0` for every `0 < p < 1`; one shared label gives
`0`. `III-up.md` section III-16b. -/
def shared_label_goal : Prop := ∀ p : ℝ, 0 < p → p < 1 → 0 < 2 * p * (1 - p) ∧ p * (1 - p) + (1 - p) * p = 2 * p * (1 - p)

/-- **III-17, the electric capacity.** With `Q_parent = 1`, the charged complete products `m_i ∈ ℤ ∖ {0}` with
`Σ m_i = 1` and `Σ|m_i| ≤ N_Q` are `{1}` for `N_Q ≤ 2` and `{1}`, `{2, −1}`, `{1, 1, −1}` for `N_Q = 3`.
`III-up.md` section III-17; the program, block 6. -/
def capacity_goal : Prop :=
  ∀ s : Multiset ℤ, (∀ m ∈ s, m ≠ 0) → s.sum = 1 →
    ((s.map (fun m => |m|)).sum ≤ 2 → s = {1}) ∧
      ((s.map (fun m => |m|)).sum ≤ 3 → s = {1} ∨ s = {2, -1} ∨ s = {1, 1, -1})

/-- **UP-T13, the proton's endpoints (conditional on BN-P05 with OPL-0102, the measured ordering and OP-02's
energy).** For any finite set of wholes with signed counts `B_i`, rest energies `E_i` and kinetic energies
`K_i ≥ 0`: if every whole with `B ≠ 0` has `E_p ≤ E_i`, `Σ B_i = 1` and `Σ (E_i + K_i) = E_p`, then one whole has
`B ≠ 0`, rest energy `E_p` and no kinetic energy, and every other part has `B = 0` and zero energy: no
change. The decay-endpoint set is empty. `III-up.md` section III-17, "The proton's endpoints". -/
def proton_endpoint_goal : Prop :=
  ∀ (n : ℕ) (B : Fin n → ℤ) (E K : Fin n → ℝ) (Ep : ℝ), 0 < Ep →
    (∀ i, B i ≠ 0 → Ep ≤ E i) → (∀ i, 0 ≤ E i ∧ 0 ≤ K i) → ∑ i, B i = 1 → ∑ i, (E i + K i) = Ep →
    ∃ i, B i ≠ 0 ∧ E i = Ep ∧ K i = 0 ∧ ∀ j, j ≠ i → B j = 0 ∧ E j = 0 ∧ K j = 0

/-- **The two-body receipts (W2), on RP premise 2.** For an initial total energy `W` and final rest energies
`D₁ + D₂ ≤ W`, `H₁ = (W² + D₁² − D₂²)/(2W)`, `H₂ = W − H₁` and
`p = √([W² − (D₁ + D₂)²][W² − (D₁ − D₂)²])/(2W)` balance energy and satisfy `H_i² − p² = D_i²`. `III-up.md`
sections III-13, III-16a, III-19 and III-20. -/
def two_body_goal : Prop :=
  ∀ W D₁ D₂ : ℝ, 0 < W → 0 ≤ D₁ → 0 ≤ D₂ → D₁ + D₂ ≤ W →
    let H₁ := (W ^ 2 + D₁ ^ 2 - D₂ ^ 2) / (2 * W)
    let H₂ := W - H₁
    let p := √((W ^ 2 - (D₁ + D₂) ^ 2) * (W ^ 2 - (D₁ - D₂) ^ 2)) / (2 * W)
    H₁ + H₂ = W ∧ H₁ ^ 2 - p ^ 2 = D₁ ^ 2 ∧ H₂ ^ 2 - p ^ 2 = D₂ ^ 2

/-- **III-19, the encounter's signed counts.** `π⁺p`: `Q = 1 + 1 = 2`, `B = 0 + 1 = 1`, `I₃ = 1 + 1/2 = 3/2`,
`H_f = 0`, `D_h = 2(2 − 3/2) − 1 − 0 = 0`, the numbers of the up-only whole `Δ⁺⁺`; and the dictionary counts
`(1, −1) + (2, 1) = (3, 0)`. `III-up.md` section III-19. -/
def encounter_counts_goal : Prop :=
  Row.rosterQ .H15a + Row.rosterQ .H01a = Row.rosterQ .H06a ∧
    Row.rosterB .H15a + Row.rosterB .H01a = Row.rosterB .H06a ∧
    Row.roster2I3 .H15a + Row.roster2I3 .H01a = Row.roster2I3 .H06a ∧
    (2 : ℚ) * (2 - 3/2) - 1 - 0 = 0 ∧ ((1 : ℤ) + 2, (-1 : ℤ) + 1) = (3, 0)

/-- **UP-T12, the survival law (conditional on DY T3).** A constant opportunity rate and split share give
`S(u) = e^{−rpu}`; a lifetime identifies only `λ = rp`: for every `r ≥ λ > 0`, `p = λ/r` gives the same curve.
`III-up.md` section III-20, "Survival". -/
def survival_goal : Prop :=
  (∀ (S : ℝ → ℝ) (r p : ℝ), S 0 = 1 → (∀ u, HasDerivAt S (-(r * p) * S u) u) →
      ∀ u, S u = Real.exp (-(r * p) * u)) ∧
    ∀ lam r : ℝ, 0 < lam → lam ≤ r → r * (lam / r) = lam ∧ 0 < lam / r ∧ lam / r ≤ 1

/-- **III-31, the annihilation count bound.** With the quoted `m_π± = 139.57039` MeV and the implied
`E_p = 938.2724` MeV (IMPORT evaluations), `⌊2E_p/m_π⌋ = 13`, and with zero total charge an even number of
charged pions, at most `12`. `III-up.md` section III-31. -/
def annihilation_count_goal : Prop :=
  ⌊(2 * 938.2724 : ℝ) / 139.57039⌋ = 13 ∧ ∀ n : ℕ, n ≤ 13 → Even n → n ≤ 12

/-- **III-16a, the deuteron's electric preparations.** Two disjoint intervals with the proton's and the
neutron's thirds have least energy `3 + 7/3 = 16/3`; one interval with all six shares `9`; one unit circle
`1`, in units `ω₁s_*`. `III-up.md` section III-16a. -/
def deuteron_preparations_goal : Prop :=
  Quarks.Up.Targets.Electric.least_energy_goal [2/3, 2/3, -1/3] 3 ∧
    Quarks.Up.Targets.Electric.least_energy_goal [2/3, -1/3, -1/3] (7/3) ∧ (3 + 7/3 : ℝ) = 16/3 ∧
    Quarks.Up.Targets.Electric.least_energy_goal [2/3, 2/3, -1/3, 2/3, -1/3, -1/3] 9 ∧
    Quarks.Up.Targets.Electric.least_energy_goal [1] 1

end Quarks.Up.Targets.Wholes
