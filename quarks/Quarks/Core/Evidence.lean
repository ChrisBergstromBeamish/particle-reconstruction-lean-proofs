import Mathlib
import Quarks.Core.Types

/-!
# Quarks.Core.Evidence (QS-02B, statement phase): evidence edition 1

The unknowns, the observables, the observation rows on file and the one agreement predicate
`Agrees d θ` (`QS-01_plan.md` section 7, "The constants procedure", steps 1 to 4), with its subset form
`AgreesOn`, the admissible data domain `Admissible` and the omission witness `OmissionWitness` that the
contract reserves (contract `interface`; gap QS-02A-D5).

**What the predicate contains, and why (evidence edition 1).** Every row of `quarks/reports/observations.json`
(the census of all six appendices, the hadron roster and the frozen evidence bundle `III-pat`) is listed
there with its label, class and use. A row enters `Agrees` exactly when a forward map from the unknowns
to its reading is derived in the sources; every other row is registered there with its missing map. The
rows that enter:

* the three historical anchors on file (oil drops 1913, stopping potentials 1916, torsion arm 1798),
  in the logarithmic form of the pilot's `Pilot.Fits.Constants` (`P_REPORT.md` section 1a; manuscript
  section 3.5); their reductions are the HIST premise atoms;
* the four evaluated neutral-meson rate windows, on the domain where the source reads each window as
  the admitted set (manuscript section 2.3), as the exact disconnected condition: a rate in `[l, u]` at
  an integer gap `d ≥ 1` with spacing `Ω_F = π v_F/L_F`;
* the whole charges of the 41 roster wholes (OBSERVED as reported, BNC-E01), on the electric modal
  unknowns: the modal circulations of each whole, in units of the proton's total circulation, sum to its
  charge (electric P5 with `e = q_p`);
* the measured whole spins of the subset the appendices name (`p`, `n`: `j = 1/2`; `π`: `j = 0`;
  `III-up.md` section III-21), on the spin-sector unknowns `ℓ = |k| + 2h`, `2j = ℓ`;
* the whole rest energies, on the ownership, store-energy and binding unknowns of each whole (OP02-E3);
  edition 1 enters none of their values (each is an evaluation whose eligibility is traced entry by entry
  in QS-10B), so this component holds for every `θ` until a value is supplied.

A value that is not on file is `none`, never zero. The unknowns keep the electric modal shares (every
documented alternative preparation, thirds, halves and single circle, is a value of them), the colour line
assignment, the reversal choice, the bottom share, the spin sectors, the flavour gaps, the store ownership
and the binding terms explicit. Nothing here is a premise: the forward maps rest on the premise atoms
named in each row's docstring and in `observations.json`.

Comparison values (standard assignments, the BN-E15 dictionary, scheme-dependent quark rest energies) are
kept under `Comparison`; no evidence predicate, observable, row, atom or role theorem uses them (G9).
-/

namespace Quarks.Core.Evidence

noncomputable section

open Real Quarks.Core.Types.Common

/-! ## The unknowns -/

/-- The 27 constants of the seven spaces: 25 intrinsic, the clock-comparison speed `C` and the far-source
normalization `G` (manuscript section 3.5; the order of `Patterns.Finite.Ranks.PhysicalScale`). -/
inductive Const
  | LQ | vQ | αQ | κQ | sQ
  | aC | νC | MC
  | LF | vF | IF
  | ΩS | sS
  | aI | vI | κI | C
  | aG | vG | κG | lamG | G
  | RE | cE | κE | g | η
  deriving DecidableEq, Fintype

/-- The three historical anchors on file (manuscript section 3.5). -/
inductive Anchor
  | oil | voltage | torsion
  deriving DecidableEq, Fintype

/-- The 24 candidate observations that the documents name for the constants not yet fixed (manuscript
section 3.5; `P_REPORT.md` section 1a). They are observables, not rows on file. -/
inductive Candidate
  | cQ_len | cQ_mode | cQ_energy
  | cC_len | cC_mode | cC_energy
  | cF_len | cF_mode | cF_energy
  | cS_beat | cS_flip
  | cI_len | cI_mode | cI_energy | cI_clock
  | cG_len | cG_mode | cG_energy | cG_tide
  | cE_len | cE_mode | cE_energy | cE_cycle | cE_force
  deriving DecidableEq, Fintype

/-- The four neutral-meson systems with published rate windows (manuscript section 2.3). -/
inductive MesonSystem
  | K | D | Bd | Bs
  deriving DecidableEq, Fintype

/-- The seven stores of a whole, one per internal space, for the ownership unknowns (OP02-E3). -/
inductive Store
  | electric | colour | flavour | spin | inertia | gravCoupling | chargeCoupling
  deriving DecidableEq, Fintype

/-- The two documented colour assignments: the line assignment of UP-N1 and I-col's common-neutral
assignment (`III-up.md` section III-33). -/
inductive ColourAssignment
  | line | commonNeutral
  deriving DecidableEq, Fintype

/-- The two documented reversal products: `𝒞` with the marked colour reflection and `𝒞'` with the identity
on colour (`III-up.md` section III-22). -/
inductive ReversalChoice
  | withColourReflection | colourIdentity
  deriving DecidableEq, Fintype

/-- A point of the unknowns: the logarithms of the 27 constants, and the species and preparation unknowns
with the documented alternatives kept explicit. -/
structure Theta where
  /-- The logarithm of each constant. -/
  c : Const → ℝ
  /-- The signed electric modal circulations `J_{w,n}` of each roster whole, `share w n` for the mode `n ≥ 1`,
  in units of the proton's total circulation (unresolved; thirds, halves and single circle are values of it).
  The value at `n = 0` is no mode (`f₀ = 0` carries no circulation) and no row reads it. -/
  share : Whole → ℕ → ℝ
  /-- The spin degree `ℓ` of the occupied sector of each whole. -/
  spinDegree : Whole → ℕ
  /-- The spin winding `k` of each whole. -/
  spinWinding : Whole → ℤ
  /-- The integer gap `d` of each neutral-meson system. -/
  gap : MesonSystem → ℕ
  /-- The ownership indicator of each store of each whole (`1` carried on the centre clock, `0` not). -/
  owned : Whole → Store → ℝ
  /-- The energy of each store of each whole, in one observer's units. -/
  storeEnergy : Whole → Store → ℝ
  /-- The signed interaction and binding energy of each whole, counted once. -/
  binding : Whole → ℝ
  /-- The colour assignment in use. -/
  colourAssignment : ColourAssignment
  /-- The reversal product in use. -/
  reversal : ReversalChoice
  /-- The bottom fifth-mode share `ρ` of the family `0 < ρ < 1` (manuscript section 3.6). -/
  bottomShare : ℝ

/-- The data of one evidence edition: the values of the rows on file, each `none` where no value is on
file. -/
structure Data where
  /-- The logarithm of each anchor's reduced value. -/
  anchor : Anchor → ℝ
  /-- The rate window `[l, u]` of each neutral-meson system, in rad/ns. -/
  window : MesonSystem → Option (ℝ × ℝ)
  /-- The reported whole charge `Q = q/e`. -/
  charge : Whole → Option ℤ
  /-- The measured whole spin, as `2j`. -/
  twiceSpin : Whole → Option ℕ
  /-- The evaluated whole rest energy, in MeV. -/
  restEnergy : Whole → Option ℝ

/-- The rows of the predicate. -/
inductive RowKey
  | anchor (a : Anchor)
  | window (s : MesonSystem)
  | charge (w : Whole)
  | spin (w : Whole)
  | restEnergy (w : Whole)

/-! ## The observables -/

namespace Obs

/-- The exponent row of each anchor on the logarithms of the constants (the pilot's table: oil `κ_Q s_Q`,
voltage `1/κ_Q`, torsion `G`). -/
def anchorRow : Anchor → Const → ℚ
  | .oil, .κQ => 1
  | .oil, .sQ => 1
  | .voltage, .κQ => -1
  | .torsion, .G => 1
  | _, _ => 0

/-- The exponent row of each candidate observation (the pilot's `Pilot.P.Constants.row`). -/
def candidateRow : Candidate → Const → ℚ
  | .cQ_len, .LQ => 1
  | .cQ_mode, .LQ => -1
  | .cQ_mode, .vQ => 1
  | .cQ_energy, .LQ => -1
  | .cQ_energy, .vQ => 2
  | .cQ_energy, .αQ => 1
  | .cC_len, .aC => 1
  | .cC_mode, .νC => 1
  | .cC_energy, .νC => 2
  | .cC_energy, .MC => 1
  | .cF_len, .LF => 1
  | .cF_mode, .LF => -1
  | .cF_mode, .vF => 1
  | .cF_energy, .LF => -2
  | .cF_energy, .vF => 2
  | .cF_energy, .IF => 1
  | .cS_beat, .ΩS => 1
  | .cS_flip, .sS => 1
  | .cI_len, .aI => 1
  | .cI_mode, .aI => -1
  | .cI_mode, .vI => 1
  | .cI_energy, .aI => -2
  | .cI_energy, .vI => 2
  | .cI_energy, .κI => 1
  | .cI_clock, .C => 1
  | .cG_len, .aG => 1
  | .cG_mode, .aG => -1
  | .cG_mode, .vG => 1
  | .cG_energy, .aG => -2
  | .cG_energy, .vG => 2
  | .cG_energy, .κG => 1
  | .cG_tide, .lamG => 1
  | .cE_len, .RE => 1
  | .cE_mode, .RE => -1
  | .cE_mode, .cE => 1
  | .cE_energy, .RE => -2
  | .cE_energy, .cE => 2
  | .cE_energy, .κE => 1
  | .cE_cycle, .η => -1
  | .cE_force, .g => 1
  | .cE_force, .η => 1
  | _, _ => 0

/-- The logarithmic reading of an anchor, `Σ_x row(a, x) θ_x`. -/
def anchor (a : Anchor) (θ : Theta) : ℝ := ∑ x, (anchorRow a x : ℝ) * θ.c x

/-- The logarithmic reading of a candidate observation. -/
def candidate (o : Candidate) (θ : Theta) : ℝ := ∑ x, (candidateRow o x : ℝ) * θ.c x

/-- The flavour spacing `Ω_F = π v_F/L_F`. -/
def spacing (θ : Theta) : ℝ := π * Real.exp (θ.c .vF - θ.c .LF)

/-- The rest-energy reading of a whole at fixed velocity: the owned stores, each once, and the binding. -/
def restEnergy (w : Whole) (θ : Theta) : ℝ := (∑ s, θ.owned w s * θ.storeEnergy w s) + θ.binding w

/-- The reading of one constant itself (for statements of fixing). -/
def constant (x : Const) (θ : Theta) : ℝ := θ.c x

end Obs

/-! ## The rows -/

/-- What row `r` of the data `d` requires of the unknowns `θ`. A row with no value on file requires
nothing. -/
def holds : RowKey → Data → Theta → Prop
  | .anchor a, d, θ => Obs.anchor a θ = d.anchor a
  | .window s, d, θ => ∀ lu : ℝ × ℝ, d.window s = some lu →
      1 ≤ θ.gap s ∧ lu.1 ≤ θ.gap s * Obs.spacing θ ∧ θ.gap s * Obs.spacing θ ≤ lu.2
  | .charge w, d, θ => ∀ q : ℤ, d.charge w = some q → HasSum (fun n : ℕ => θ.share w (n + 1)) (q : ℝ)
  | .spin w, d, θ => ∀ j : ℕ, d.twiceSpin w = some j →
      θ.spinDegree w = j ∧ |θ.spinWinding w| ≤ (θ.spinDegree w : ℤ) ∧
        (θ.spinDegree w : ℤ) ≡ θ.spinWinding w [ZMOD 2]
  | .restEnergy w, d, θ => ∀ e : ℝ, d.restEnergy w = some e →
      (∀ s, θ.owned w s = 0 ∨ θ.owned w s = 1) ∧ Obs.restEnergy w θ = e

/-- The one agreement predicate: `θ` agrees with every row of the data `d`. -/
def Agrees (d : Data) (θ : Theta) : Prop := ∀ r : RowKey, holds r d θ

/-- Agreement on a subset of the rows. -/
def AgreesOn (rows : Set RowKey) (d : Data) (θ : Theta) : Prop := ∀ r ∈ rows, holds r d θ

/-- The admissible data domain: windows with `0 < l ≤ u` and positive rest energies. -/
def Admissible (d : Data) : Prop :=
  (∀ s (lu : ℝ × ℝ), d.window s = some lu → 0 < lu.1 ∧ lu.1 ≤ lu.2) ∧
    ∀ w (e : ℝ), d.restEnergy w = some e → 0 < e

/-- An omission witness: two points that agree on the rows `rows` and differ in the quantity `x`. -/
def OmissionWitness (rows : Set RowKey) (d : Data) (x : Theta → ℝ) (θ θ' : Theta) : Prop :=
  AgreesOn rows d θ ∧ AgreesOn rows d θ' ∧ x θ ≠ x θ'

/-! ## The observation rows of edition 1 -/

namespace Row

/-- The reported whole charge `Q` of each roster whole (BNC-E01, OBSERVED as reported;
`III-hadrons.md`, "Frozen roster"). -/
def rosterQ : Whole → ℤ
  | .H01a => 1 | .H01b => 0 | .H02 => 0 | .H03a => 1 | .H03b => 0 | .H03c => -1
  | .H04a => 0 | .H04b => -1 | .H05 => -1 | .H06a => 2 | .H06b => 1 | .H06c => 0 | .H06d => -1
  | .H07 => 1 | .H08 => 2 | .H09 => 0 | .H10 => 0 | .H11 => 2 | .H12 => 0 | .H13 => -1
  | .H14 => -1 | .H15a => 1 | .H15b => 0 | .H15c => -1 | .H16a => 1 | .H16b => 0
  | .H17a => -1 | .H17b => 0 | .H18 => 0 | .H19a => 1 | .H19b => 0 | .H20 => 1
  | .H21a => 1 | .H21b => 0 | .H22 => 0 | .H23 => 1 | .H24a => 0 | .H24b => 0
  | .H25 => 1 | .H26 => 1 | .H27 => 1

/-- The classified doubled strong isospin `2I₃` (BNC-E01, IMPORT classification). -/
def roster2I3 : Whole → ℤ
  | .H01a => 1 | .H01b => -1 | .H02 => 0 | .H03a => 2 | .H03b => 0 | .H03c => -2
  | .H04a => 1 | .H04b => -1 | .H05 => 0 | .H06a => 3 | .H06b => 1 | .H06c => -1 | .H06d => -3
  | .H07 => 0 | .H08 => 2 | .H09 => -1 | .H10 => 0 | .H11 => 1 | .H12 => 0 | .H13 => -2
  | .H14 => -1 | .H15a => 2 | .H15b => 0 | .H15c => -2 | .H16a => 1 | .H16b => -1
  | .H17a => -1 | .H17b => 1 | .H18 => 0 | .H19a => 1 | .H19b => -1 | .H20 => 0
  | .H21a => 1 | .H21b => -1 | .H22 => 0 | .H23 => 0 | .H24a => 0 | .H24b => 0
  | .H25 => 1 | .H26 => 2 | .H27 => 0

/-- The classified signed baryon count `B` (BNC-E01, IMPORT classification). -/
def rosterB : Whole → ℤ
  | .H01a => 1 | .H01b => 1 | .H02 => 1 | .H03a => 1 | .H03b => 1 | .H03c => 1
  | .H04a => 1 | .H04b => 1 | .H05 => 1 | .H06a => 1 | .H06b => 1 | .H06c => 1 | .H06d => 1
  | .H07 => 1 | .H08 => 1 | .H09 => 1 | .H10 => 1 | .H11 => 1 | .H12 => 1 | .H13 => 1
  | .H14 => -1 | .H25 => 1 | _ => 0

/-- The classified strangeness `S` (BNC-E01, IMPORT classification). -/
def rosterS : Whole → ℤ
  | .H02 => -1 | .H03a => -1 | .H03b => -1 | .H03c => -1 | .H04a => -2 | .H04b => -2 | .H05 => -3
  | .H09 => -1 | .H10 => -2 | .H16a => 1 | .H16b => 1 | .H17a => -1 | .H17b => -1 | .H20 => 1
  | .H22 => -1 | _ => 0

/-- The classified charm `C` (BNC-E01, IMPORT classification). -/
def rosterC : Whole → ℤ
  | .H07 => 1 | .H08 => 1 | .H09 => 1 | .H10 => 1 | .H11 => 2 | .H19a => 1 | .H19b => 1 | .H20 => 1
  | .H23 => 1 | .H27 => 2 | _ => 0

/-- The classified bottomness `B'` (BNC-E01, IMPORT classification). -/
def rosterBp : Whole → ℤ
  | .H12 => -1 | .H13 => -1 | .H21a => 1 | .H21b => 1 | .H22 => 1 | .H23 => 1 | _ => 0

/-- The measured whole spins `2j` named by the appendices: `p`, `n` (`j = 1/2`) and `π⁺, π⁰, π⁻` (`j = 0`)
(`III-up.md` section III-21, "Spin parity"; BN-E03). Every other roster entry is `none` in edition 1: its
listed `j` is an evaluated assignment whose measured status is traced entry by entry in a later edition. -/
def measuredTwiceSpin : Whole → Option ℕ
  | .H01a => some 1 | .H01b => some 1 | .H15a => some 0 | .H15b => some 0 | .H15c => some 0
  | _ => none

/-- The rate windows of the four neutral-meson systems in rad/ns (evaluated, IMPORT; manuscript
section 2.3): `K` `[5.284, 5.302]`, `D` `[8.81, 11.13]`, `B_d` `[504.9, 508.7]`, `B_s` `[17760, 17772]`. -/
def mesonWindow : MesonSystem → Option (ℝ × ℝ)
  | .K => some (5.284, 5.302)
  | .D => some (8.81, 11.13)
  | .Bd => some (504.9, 508.7)
  | .Bs => some (17760, 17772)

/-- The logarithms of the three anchors' reduced values (manuscript section 3.5): the oil-drop step
`Δ = 4.774·10⁻¹⁰` statC (`log κ_Q + log s_Q`), the sodium stopping slope `S_Na = 4.128·10⁻¹⁵` V s
(`−log κ_Q = log(S_Na/(600π))`), and `G = 6.73858·10⁻¹¹` m³ kg⁻¹ s⁻² from the torsion-arm inverse. -/
def anchorValue : Anchor → ℝ
  | .oil => Real.log (4.774e-10)
  | .voltage => Real.log (4.128e-15 / (600 * π))
  | .torsion => Real.log (6.73858e-11)

/-- Evidence edition 1. -/
def edition1 : Data where
  anchor := anchorValue
  window := mesonWindow
  charge := fun w => some (rosterQ w)
  twiceSpin := measuredTwiceSpin
  restEnergy := fun _ => none

end Row

/-! ## Comparison values (IMPORT, comparison only; used by no evidence predicate, observable, row,
premise atom or role theorem) -/

namespace Comparison

/-- BNC-E02, the comparison entry of the up quark, `(Q, B) = (2/3, 1/3)` (IMPORT, comparison only). -/
def upEntry : ℚ × ℚ := (2 / 3, 1 / 3)

/-- The reversed comparison entry, `(Q, B) = (−2/3, −1/3)`. -/
def antiUpEntry : ℚ × ℚ := (-2 / 3, -1 / 3)

/-- BN-E15's additive dictionary for the down-type component, `(Q, B) = (−1/3, 1/3)` (IMPORT). -/
def downEntry : ℚ × ℚ := (-1 / 3, 1 / 3)

/-- The listing's u-quark rest-energy entry, `2.16 ± 0.07` MeV (Q002M, value type V, an evaluation in a
calculation scheme; `properties_quarks.md`; comparison only). -/
def upRestEnergyListing : ℝ := 2.16

end Comparison

end

end Quarks.Core.Evidence
