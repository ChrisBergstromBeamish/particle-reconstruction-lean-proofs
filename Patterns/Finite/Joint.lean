import Mathlib

/-!
# The joint fixtures of the closing document (agent A, LEAN-2A)

Certified module; imports only `Mathlib`. Claims: T.IMAGE strictness and T.PAIR on the
three-space fixture, the seven-sign fixture, the capacity fixture, the sampling and
all-agree counts, and T.EVENT's CE branch balances (T252-309, T297-305; I-orth's
three-space proof; the worked branches of `work/I-sp.md` 408-460).

**Setup (the author's words, HINT, 28 November 2026, `msg_714`, OPL-0006, no ruling ID
supplied):** "A record isn't anything. It's just an observation that collapses the wave
function" / "Yes, and remember that our premise that it collapses everywhere at once and
separately in each internal dimension". The CE branch arithmetic below is the constructed
fixture on I03-TIME (conditionally constructed on COL-P08-P16, C-LIFT/C-DOMAIN and the CE
preparation) and I03-SPACE (conditionally constructed on GEO-E06, LT-P04-P09, FC57,
COL-P17); this module proves the finite arithmetic of that fixture and adds no premise,
in particular no propagation time for the update and no occurrence law.
-/

namespace Patterns.Finite.Joint

/-! ## The three-space fixture (T297, I-orth three-space proof) -/

/-- Fixing the total `E_I = Ē_I - U₀xy` gives `w = (Ē_I - E_I)/U₀ = xy`. -/
theorem fixed_total_reading (Ebar U0 x y EI : ℝ) (hU : U0 ≠ 0) (h : EI = Ebar - U0 * x * y) :
    (Ebar - EI) / U0 = x * y := by
  rw [h]; field_simp; ring

/-- The eight sign triples `(x, y, w) ∈ {±1}³`. -/
def triples : List (ℤ × ℤ × ℤ) :=
  [1, -1].flatMap fun x => [1, -1].flatMap fun y => [1, -1].map fun w => (x, y, w)

/-- The joint image on the fixed-total preparation: `w = xy`. -/
def jointTriples : List (ℤ × ℤ × ℤ) := triples.filter (fun t => t.2.2 == t.1 * t.2.1)

/-- T297: four of eight triples remain, every pair projection still has all four sign
pairs, and the joint image is strictly smaller than the product of its coordinate images. -/
theorem three_space_fixture :
    triples.length = 8 ∧ jointTriples.length = 4 ∧
    (jointTriples.map (fun t => (t.1, t.2.1))).dedup.length = 4 ∧
    (jointTriples.map (fun t => (t.1, t.2.2))).dedup.length = 4 ∧
    (jointTriples.map (fun t => (t.2.1, t.2.2))).dedup.length = 4 ∧
    jointTriples.contains (1, 1, -1) = false ∧
    ((jointTriples.map (·.1)).contains 1 && (jointTriples.map (·.2.1)).contains 1 &&
      (jointTriples.map (·.2.2)).contains (-1)) = true := by
  decide

/-- T297: in the worked units `Ē_I = 1, U₀ = 1/4, κ_Iω_I² = 1`, the two inertia energies
are `3/4, 5/4`, and `E = κω²A²/2` gives squared amplitudes `3/2, 5/2`. -/
theorem fixture_amplitudes :
    ((1:ℚ) - 1/4 * 1 * 1, (1:ℚ) - 1/4 * 1 * (-1)) = (3/4, 5/4) ∧
    2 * (3/4 : ℚ) = 3/2 ∧ 2 * (5/4 : ℚ) = 5/2 ∧
    Real.sqrt (3/2) ^ 2 / 2 = 3/4 ∧ Real.sqrt (5/2) ^ 2 / 2 = 5/4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.sq_sqrt (by norm_num)]; norm_num

/-! ## The seven-sign fixture (T297, T666-676 `joint`) -/

/-- All seven-bit sign assignments, as lists of length 7. -/
def allSevenSigns : List (List Bool) :=
  (List.range 128).map (fun m => (List.range 7).map (fun j => decide (m / 2 ^ j % 2 = 1)))

/-- The program's fibre: bit 2 is the exclusive or of bits 0 and 1 (`w = xy` in signs),
with four further free binary readings. -/
def jointSigns : List (List Bool) := allSevenSigns.filter (fun a => a[2]! == xor a[0]! a[1]!)

def pairProjection (l : List (List Bool)) (i j : Fin 7) : List (Bool × Bool) :=
  (l.map (fun a => (a[i.val]!, a[j.val]!))).dedup

/-- Contract D1 `seven_sign_fixture`: 64 of 128, and each of the 21 pair projections
has all four possibilities. -/
theorem seven_sign_fixture :
    jointSigns.length = 64 ∧ allSevenSigns.length = 128 ∧
    (∀ i j : Fin 7, i ≠ j → (pairProjection jointSigns i j).length = 4) := by
  decide +kernel

/-- The 128 assignments are distinct, and the fibre is a strict subset of them. -/
theorem seven_sign_strict :
    allSevenSigns.dedup.length = 128 ∧ allSevenSigns.all (fun a => a.length == 7) = true ∧
    (allSevenSigns.filter (fun a => !jointSigns.contains a)).length = 64 := by
  decide +kernel

/-- T263-268: the 21 pair claims are indexed by the unordered pairs of the seven spaces. -/
theorem twenty_one_pairs :
    Nat.choose 7 2 = 21 ∧
    ((List.finRange 7).flatMap (fun i => (List.finRange 7).filterMap
      (fun j => if i < j then some (i, j) else none))).length = 21 := by
  decide

/-! ## Capacity, sampling and the all-agree count (T297, T305) -/

/-- The capacity triples: `b ∈ {0,1}³` with `B' = d(5/2 - Σbᵢ) ≥ 0` (`d > 0`). -/
def capacityTriples : List (ℕ × ℕ × ℕ) :=
  ([0, 1].flatMap fun a => [0, 1].flatMap fun b => [0, 1].map fun c => (a, b, c)).filter
    (fun t => decide (2 * (t.1 + t.2.1 + t.2.2) ≤ 5))

/-- The integer form of the capacity condition is `Σbᵢ ≤ 5/2`. -/
theorem capacity_condition (a b c : ℕ) :
    2 * (a + b + c) ≤ 5 ↔ ((a + b + c : ℕ) : ℚ) ≤ 5/2 := by
  constructor
  · intro h
    have : ((2 * (a + b + c) : ℕ) : ℚ) ≤ 5 := by exact_mod_cast h
    push_cast at this ⊢; linarith
  · intro h
    have : ((2 * (a + b + c) : ℕ) : ℚ) ≤ 5 := by push_cast at h ⊢; linarith
    exact_mod_cast this

/-- The two common supports `++…+` and `−−…−` among the 128 seven-coordinate placements. -/
def commonSupports : List (List Bool) :=
  allSevenSigns.filter (fun a => a.all id || a.all not)

/-- Contract D1 `capacity_and_sampling`, with the all-agree share `2/128`. -/
theorem capacity_and_sampling :
    capacityTriples.length = 7 ∧ commonSupports.length = 2 ∧
    2*(3/4 : ℚ)*(1/4) = 3/8 ∧ (commonSupports.length : ℚ) / allSevenSigns.length = 2/128 := by
  refine ⟨by decide, by decide +kernel, by norm_num, ?_⟩
  have h1 : commonSupports.length = 2 := by decide +kernel
  have h2 : allSevenSigns.length = 128 := by decide +kernel
  rw [h1, h2]; norm_num

/-- The eighth capacity triple needs negative remaining energy: `5/2 - 3 < 0`. -/
theorem capacity_eighth : (5/2 : ℚ) - (1 + 1 + 1) < 0 := by norm_num

/-- T305: with only `++` and `−−` occurring with shares `3/4, 1/4`, independent draws
of the two signs put `3/4·1/4 + 1/4·3/4 = 3/8` on the two unsupported outcomes. -/
theorem independent_draw_share :
    (3/4 : ℚ) * (1/4) + (1/4) * (3/4) = 3/8 ∧ (3/4 : ℚ) * (3/4) + (1/4) * (1/4) + 3/8 = 1 := by
  norm_num

/-! ## T.EVENT: the CE branches (T305; `work/I-sp.md` 449-455) -/

/-- The two supported outcomes `σ = +` (`true`) and `σ = −` (`false`). -/
abbrev CEOutcome := Bool

/-- Owned energies in units of `ΓQ`: spin wave plus the complete interaction, top
rotation, scalar oscillator, pointer. -/
def initialEnergies : List ℚ := [21/4, 1/4, 1, 1/4]
def finalEnergies (b : CEOutcome) : List ℚ := if b then [5, 1/4, 3/2, 0] else [6, 1/4, 1/2, 0]

def finalEnergy (b : CEOutcome) : ℚ := (finalEnergies b).sum
def initialEnergy : ℚ := initialEnergies.sum

/-- Spin and top angular momenta: the preparation has `L = -S`; after either sign
`L' = -S'` (I-sp 446). The linear momentum of every owner of the point laboratory is
zero before and after (S386: `ΔP = 0`). -/
def initialAngularTotal (S : Fin 3 → ℝ) : Fin 3 → ℝ := S + (-S)
def finalAngularTotal (S' : Fin 3 → ℝ) : Fin 3 → ℝ := S' + (-S')
def initialMomentum : Fin 3 → ℝ := 0
def finalMomentum (_b : CEOutcome) : Fin 3 → ℝ := 0

/-- Contract D1 `ce_branch_balances` (energy part, both branches `27/4`), with the
momentum and angular totals of the constructed branches. -/
theorem ce_branch_balances (b : CEOutcome) (S S' : Fin 3 → ℝ) :
    finalEnergy b = (27/4 : ℚ) ∧ initialEnergy = 27/4 ∧
    finalMomentum b = initialMomentum ∧ finalAngularTotal S' = initialAngularTotal S := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · cases b <;> simp [finalEnergy, finalEnergies] <;> norm_num
  · simp [initialEnergy, initialEnergies]; norm_num
  · simp [finalAngularTotal, initialAngularTotal]

/-- I-sp 449-455: the available `1 + 1/4 = 1.25` exceeds the largest branch cost
`D_- = 1/4 + 1/2 = 0.75`; branch costs `D_σ = 1/4 - σ/2`. -/
theorem ce_capacity : (1 : ℚ) + 1/4 = 5/4 ∧ max (1/4 - 1/2) (1/4 + 1/2 : ℚ) = 3/4 ∧ (3/4 : ℚ) < 5/4 := by
  norm_num

/-- I-sp 455: the printed spin changes in units of `Q` agree with `ΔS = σn_*/2 - S_*/Q`
computed from the printed crossing axis `n_*` and spin `S_*/Q` (I-sp 444): exactly in the
first two components of both branches, and within half a unit of the tenth place in the
third. The third components land exactly on that half unit (`5·10⁻¹¹`), because the
inputs `n_*, S_*` are themselves printed to ten places; this is a consistency check of
printed decimals, not an enclosure of the unrounded values. -/
theorem ce_spin_changes :
    (284699828/10^10 : ℚ)/2 - 4187777105/10^10 = -4045427191/10^10 ∧
    (1783075562/10^10 : ℚ)/2 - (-891537781/10^10) = 1783075562/10^10 ∧
    |(9835628477/10^10 : ℚ)/2 - 2582185761/10^10 - 2335628477/10^10| = 5/10^11 ∧
    -(284699828/10^10 : ℚ)/2 - 4187777105/10^10 = -4330127019/10^10 ∧
    -(1783075562/10^10 : ℚ)/2 - (-891537781/10^10) = 0 ∧
    |-(9835628477/10^10 : ℚ)/2 - 2582185761/10^10 - (-75/100)| = 5/10^11 := by
  norm_num [abs_of_pos, abs_of_neg]

end Patterns.Finite.Joint

section Axioms
open Patterns.Finite.Joint
#print axioms fixed_total_reading
#print axioms three_space_fixture
#print axioms fixture_amplitudes
#print axioms seven_sign_fixture
#print axioms seven_sign_strict
#print axioms twenty_one_pairs
#print axioms capacity_condition
#print axioms capacity_and_sampling
#print axioms capacity_eighth
#print axioms independent_draw_share
#print axioms ce_branch_balances
#print axioms ce_capacity
#print axioms ce_spin_changes
end Axioms
