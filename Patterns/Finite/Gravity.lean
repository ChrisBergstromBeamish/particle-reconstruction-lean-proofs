import Mathlib

/-!
# V.G, G.WIDTH and the literal discrepancy G.WIDTH.ONE (agent A, LEAN-2A)

Certified module; imports only `Mathlib`. Claims: V.G and G.WIDTH (G38-271, G314-330,
G711-730, T20, T246-248) and E1 `G.WIDTH.ONE` (G325-328, G723-730).

Data (generator `reports/scripts/gen_gravity.py`): the 53 block headings of
`evidence/III-pat/gravity_tests.md`; the block classification, the seven labelled
comparisons and the 34 distinct comparisons `(reported value, equal-fall value, quoted
width)` from the GC program of `work/III-pat-gc.md`. A combined width
`sqrt(a**2+b**2)` enters as its exact square (the stated error-combination choice). The
comparison values are the document's transcription of the evidence; they are copied from
the program, not re-traced to the evidence blocks here (DIFF-27).

Labels: the equal-fall value is the consequence of spin G1 (**IMPORT**) and spin G2 / WM
carriage (**UNTRACED**) on the matched branch; the reduced numbers are **evaluated,
IMPORT** where their publications reduce instrument readings. A width is used as a
width: "outside k widths" is the predicate `|x - ref| > k·s`, nothing more.
-/

namespace Patterns.Finite.Gravity

-- BEGIN GENERATED DATA (gen_gravity.py)
-- evidence/III-pat/gravity_tests.md: 53 block headings at lines 13, 23, 33, 43, 53, 63, 73, 85, 95, 105, 115, 125, 135, 145, 155, 165, 175, 187, 197, 207, 217, 227, 237, 247, 257, 267, 279, 289, 299, 309, 319, 329, 341, 357, 367, 381, 391, 401, 411, 421, 433, 443, 453, 463, 473, 485, 495, 505, 515, 525, 546, 560, 570
/-- The block identifiers of the gravity evidence, in file order. -/
def blockIds : List String := ["1.1", "1.2", "1.3", "1.4", "1.5", "1.6", "1.7", "2.1", "2.2", "2.3", "2.4", "2.5", "2.6", "2.7", "2.8", "2.9", "2.10", "3.1", "3.2", "3.3", "3.4", "3.5", "3.6", "3.7", "3.8", "3.9", "4.1", "4.2", "4.3", "4.4", "4.5", "4.6", "5.1", "5.2", "5.3", "6.1", "6.2", "6.3", "6.4", "6.5", "7.1", "7.2", "7.3", "7.4", "7.5", "8.1", "8.2", "8.3", "8.4", "8.5", "9.1", "10.1", "10.2"]
-- work/III-pat-gc.md, GC program `@groups`: the classification of the blocks.
def groups : List (String × List String) := [("composition", ["1.1", "1.2", "1.3", "1.4"]), ("orbit", ["1.5", "1.6", "1.7"]), ("neutron_path", ["2.1", "2.2", "2.5", "2.6", "2.7", "2.9"]), ("neutron_fall", ["2.3", "2.4", "2.8", "2.10"]), ("atom_fall", ["3.1", "3.2", "3.3", "3.4", "3.5", "3.6", "3.7", "3.8", "3.9"]), ("antiatom", ["4.1", "4.2"]), ("trap_clock", ["4.3", "4.5"]), ("meson", ["4.4", "4.6", "9.1"]), ("net_force", ["5.1"]), ("radiation", ["5.2", "5.3"]), ("light_path", ["6.1", "6.2", "6.3", "6.4", "6.5"]), ("clock", ["7.1", "7.2", "7.3", "7.4", "7.5"]), ("arrival", ["8.1", "8.2", "8.3", "8.4", "8.5"]), ("external_arms", ["10.1", "10.2"])]
-- work/III-pat-gc.md, GC program `@distinct`: (reported, equal-fall value, width²).
def distinct : List (ℚ × ℚ × ℚ) := [
  (-3/2, 0, 377/50),  -- width sqrt(2.3**2+1.5**2)
  (0, 0, 121/100),  -- width 1.1
  (-1, 0, 162),  -- width sqrt(9**2+9**2)
  (3/5, 0, 961/100),  -- width 3.1
  (-5/2, 0, 49/4),  -- width 3.5
  (-9/5, 0, 196/25),  -- width 2.8
  (-21/10, 0, 961/100),  -- width 3.1
  (-6/5, 0, 121/25),  -- width 2.2
  (1/5, 0, 144/25),  -- width 2.4
  (-26/5, 0, 16),  -- width 4.0
  (-6/5, 0, 169/25),  -- width 2.6
  (9/10, 0, 10131489/1000000),  -- width 3.183
  (-21/10, 0, 144/25),  -- width 2.4
  (-4/5, 0, 169/100),  -- width 1.3
  (6251/6250, 1, 1/16000000),  -- width 0.00025
  (50019/50000, 1, 1/16000000),  -- width 0.00025
  (246/25, 1961/200, 1/625),  -- width 0.04
  (2453/250, 98049/10000, 81/25000000),  -- width 0.0018
  (6/5, 0, 289/100),  -- width 1.7
  (2/5, 0, 36/25),  -- width 1.2
  (3/10, 0, 729/25),  -- width 5.4
  (14/5, 0, 9),  -- width 3.0
  (8/5, 0, 74/5),  -- width sqrt(1.8**2+3.4**2)
  (1/5, 0, 64/25),  -- width 1.6
  (1/2, 0, 121/100),  -- width 1.1
  (-1/5, 0, 9/4),  -- width 1.5
  (7/5, 0, 196/25),  -- width 2.8
  (33/10, 0, 841/100),  -- width 2.9
  (1, 0, 49/25),  -- width 1.4
  (3/2, 0, 256/25),  -- width 3.2
  (-3/5, 0, 1369/100),  -- width 3.7
  (-5/2, 0, 1681/100),  -- width 4.1
  (-27/10, 0, 324/25),  -- width 3.6
  (3/4, 1, 17/400)  -- width sqrt(0.13**2+0.16**2)
]
-- work/III-pat-gc.md, GC program: the seven labelled comparisons (label, x, ref, width²).
def labelled : List (String × ℚ × ℚ × ℚ) := [
  ("Ti-Pt", -3/2, 0, 377/50),  -- width sqrt(2.3**2+1.5**2)
  ("Be-Al Sun", -26/5, 0, 16),  -- width 4
  ("Rb 1-s", 33/10, 0, 841/100),  -- width 2.9
  ("n carbon", 50019/50000, 1, 1/16000000),  -- width 0.00025
  ("n combined", 100011/100000, 1, 289/10000000000),  -- width 0.00017
  ("n Ramsey", 2453/250, 98049/10000, 81/25000000),  -- width 0.0018
  ("anti-H", 3/4, 1, 17/400)  -- width sqrt(0.13**2+0.16**2)
]
-- END GENERATED DATA

/-! ## V.G: the 53 blocks and their classification -/

theorem block_count : blockIds.length = 53 ∧ blockIds.dedup.length = 53 := by decide +kernel

/-- Every block is classified exactly once, and every classified identifier is a block
(the program's `unclassified` and `block mismatch` checks). -/
theorem blocks_classified :
    blockIds.all (fun b => (groups.filter (fun g => g.2.contains b)).length == 1) = true ∧
    (groups.flatMap (·.2)).all (fun x => blockIds.contains x) = true ∧
    (groups.flatMap (·.2)).length = 53 ∧ groups.length = 14 := by decide +kernel

/-! ## G.WIDTH: the 34 distinct comparisons -/

theorem distinct_count : distinct.length = 34 := by decide +kernel

/-- `|x - ref| > k·s` in squared form, `(x - ref)² > k²s²`. -/
def outside (k : ℕ) (c : ℚ × ℚ × ℚ) : Bool := decide ((k:ℚ)^2 * c.2.2 < (c.1 - c.2.1)^2)

/-- The squared form is the predicate on the width itself, for `s > 0`, `k ≥ 0`. -/
theorem outside_iff (x r s k : ℝ) (hs : 0 < s) (hk : 0 ≤ k) :
    k < |x - r| / s ↔ k^2 * s^2 < (x - r)^2 := by
  rw [lt_div_iff₀ hs, ← sq_abs (x - r)]
  constructor
  · intro h; have := mul_nonneg hk hs.le; nlinarith
  · intro h
    by_contra hc
    have hc' : |x - r| ≤ k * s := not_lt.mp hc
    have h0 : 0 ≤ |x - r| := abs_nonneg _
    nlinarith

/-- Contract D1 `fall_width_counts`: outside one, two and three quoted widths, `5, 1, 1`;
hence within one width 29 and within two 33 of the 34 (G325). -/
theorem fall_width_counts :
    (distinct.countP (outside 1), distinct.countP (outside 2), distinct.countP (outside 3)) = (5, 1, 1) ∧
    distinct.countP (fun c => !outside 1 c) = 29 ∧ distinct.countP (fun c => !outside 2 c) = 33 := by
  decide +kernel

/-- E1 `G.WIDTH.ONE`: the one comparison outside two (and outside three) widths is the
reduced neutron Ramsey number `9.8120` against `9.8049` with width `0.0018`; five lie
outside one width. -/
theorem width_one_discrepancy :
    distinct.filter (outside 2) = [(98120/10^4, 98049/10^4, (18/10^4)^2)] ∧
    distinct.filter (outside 3) = [(98120/10^4, 98049/10^4, (18/10^4)^2)] ∧
    (distinct.filter (outside 1)).length = 5 := by
  decide +kernel

/-- G325, E1: the Ramsey residual is `(9.8120 - 9.8049)/0.0018 = 3.944…` widths. -/
theorem ramsey_residual : |((98120 : ℚ)/10^4 - 98049/10^4) / (18/10^4) - 3944/1000| < 5/10^4 := by
  norm_num [abs_lt]

/-- The seven printed signed ratios `(x - ref)/width` of the GC program output, to three
places: Ti-Pt `-0.546`, Be-Al Sun `-1.300`, Rb 1-s `1.138`, n carbon `1.520`,
n combined `0.647`, n Ramsey `3.944`, anti-H `-1.213`. Stated as squared brackets of
`|x - ref|/width` together with the sign of `x - ref`. -/
def printedRatio : List ℚ := [-546/1000, -1300/1000, 1138/1000, 1520/1000, 647/1000, 3944/1000, -1213/1000]

theorem labelled_ratios :
    labelled.length = 7 ∧
    (List.zip labelled printedRatio).all (fun p =>
      let d := p.1.2.1 - p.1.2.2.1
      let w2 := p.1.2.2.2
      let t := p.2
      decide (0 < d * t) &&
      decide ((|t| - 5/10^4)^2 * w2 < d^2) && decide (d^2 < (|t| + 5/10^4)^2 * w2)) = true := by
  decide +kernel

end Patterns.Finite.Gravity

section Axioms
open Patterns.Finite.Gravity
#print axioms block_count
#print axioms blocks_classified
#print axioms distinct_count
#print axioms outside_iff
#print axioms fall_width_counts
#print axioms width_one_discrepancy
#print axioms ramsey_residual
#print axioms labelled_ratios
end Axioms
