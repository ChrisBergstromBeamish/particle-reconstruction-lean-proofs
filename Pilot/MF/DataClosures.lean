import Mathlib
import Patterns.Finite.Targets
import Patterns.Finite.Roster

/-!
# Pilot.MF.DataClosures: the seven data goals of `Patterns/Finite/Targets.lean` (decomposition pilot, track MF)

**Generated** by `reports/pilot/MF/scripts/gen_closures.py` from the table
`reports/pilot/MF/tables/closures.json`; do not edit. Every value below is transcribed by the program from the
frozen evidence (or, where a target's own stated inputs are its data, from the passage the table names), each file
checked against the package's `SHA256SUMS.txt`. The rules that select, classify and count are Lean functions
applied here to the verbatim text; each instance is a registered construction (`Pilot.Instance.*`).

The values enter at the label the evidence gives them (contract B2 `MET`, `DATA`): listing summary values are
**evaluated, IMPORT**; the compiled `R` values are **IMPORT as reductions**; the roster is **AS-P11** (UNTRACED /
IMPORT at source). A closure below is therefore a theorem about those values at those labels: it proves the
printed arithmetic, count or transcription, and no physical identification.

Finite facts are checked by `decide +kernel` (the kernel evaluates the decision procedure; no native code, no
added axiom) or by `norm_num`.
-/

namespace Pilot.MF.Data

/-! ## Text helpers (character lists) -/

def allDigitsL (l : List Char) : Bool := !l.isEmpty && l.all Char.isDigit

def natOfDigitsL (l : List Char) : ℕ := l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- A printed decimal `[-]d+[.d+]` as (integer mantissa, number of decimal places). -/
def parseDecL (l : List Char) : Option (ℤ × ℕ) :=
  let neg := l.head? == some '-'
  let body := if neg then l.drop 1 else l
  match body.splitOn '.' with
  | [a] => if allDigitsL a then some ((if neg then -1 else 1) * (natOfDigitsL a : ℤ), 0) else none
  | [a, b] => if allDigitsL a && allDigitsL b then
      some ((if neg then -1 else 1) * (natOfDigitsL (a ++ b) : ℤ), b.length) else none
  | _ => none

def parseDec (s : String) : Option (ℤ × ℕ) := parseDecL s.toList

/-- The exact rational of a parsed decimal. -/
def decQ (p : ℤ × ℕ) : ℚ := (p.1 : ℚ) / 10 ^ p.2

/-- `true` when `p` is a prefix of `s`. -/
def startsWithS (p s : String) : Bool := p.toList.isPrefixOf s.toList

/-- The first blank-delimited token. -/
def tok0L (l : List Char) : List Char := l.takeWhile (· ≠ ' ')

/-- `true` when `p` occurs in `l`. -/
def containsL (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: s => p.isPrefixOf (c :: s) || containsL p s

/-- The last blank-delimited token. -/
def tokLastL (l : List Char) : List Char := (l.reverse.takeWhile (· ≠ ' ')).reverse

/-- Split at the first occurrence of the two-character separator `a b`. -/
def splitAt2 (a b : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | [_] => none
  | x :: y :: t => if x = a ∧ y = b then some ([], t) else
      (splitAt2 a b (y :: t)).map (fun p => (x :: p.1, p.2))

/-- Split at the last occurrence of `, `: (before, after). -/
def splitLastComma (l : List Char) : Option (List Char × List Char) :=
  (splitAt2 ' ' ',' l.reverse).map (fun p => (p.2.reverse, p.1.reverse))

/-- Split at the first occurrence of `, `. -/
def splitFirstComma (l : List Char) : Option (List Char × List Char) := splitAt2 ',' ' ' l

/-- A value cell of a listing summary, `v+-e unit` or `v+a-b unit`: (value, upper error, lower error). -/
def parsePM (s : String) : Option ((ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)) :=
  let l := tok0L s.toList
  match splitAt2 '+' '-' l with
  | some (v, e) => match parseDecL v, parseDecL e with
    | some pv, some pe => some (pv, pe, pe)
    | _, _ => none
  | none =>
    let neg := l.head? == some '-'
    let body := if neg then l.drop 1 else l
    let v := body.takeWhile (· ≠ '+')
    let rest := (body.dropWhile (· ≠ '+')).drop 1
    let a := rest.takeWhile (· ≠ '-')
    let b := (rest.dropWhile (· ≠ '-')).drop 1
    match parseDecL ((if neg then ['-'] else []) ++ v), parseDecL a, parseDecL b with
    | some pv, some pa, some pb => some (pv, pa, pb)
    | _, _, _ => none

/-- One kept line of a text file: its one-based line number and its text (the whole line, or its first 40
characters where the docstring of the list says so). -/
structure TextLine where
  line : ℕ
  text : String
  deriving DecidableEq

/-- The kept lines are consecutive lines of their file. -/
def consecutive : List TextLine → Bool
  | a :: b :: t => b.line == a.line + 1 && consecutive (b :: t)
  | _ => true

/-- The colour program's `block($file, $begin, $end)` on kept lines: the first kept line matches `begin`, the last
kept line matches `end` and is the first later line that does; the result is the number of lines in between that
begin with `- `. -/
def blockCount (beginP endP : String) (ls : List TextLine) : Option ℕ :=
  match ls with
  | [] => none
  | b :: rest =>
    if startsWithS beginP b.text && consecutive ls then
      match rest.reverse with
      | [] => none
      | e :: midRev =>
        if startsWithS endP e.text && midRev.all (fun l => !startsWithS endP l.text) then
          some ((midRev.filter (fun l => startsWithS "- " l.text)).length)
        else none
    else none

/-- The lines strictly inside a kept block. -/
def blockInside (ls : List TextLine) : List TextLine := (ls.drop 1).dropLast

/-- Counts of `- ` lines after each line beginning with `headP`, in order of appearance. -/
def subCountsAux (headP : String) : List TextLine → List ℕ → List ℕ
  | [], acc => acc.reverse
  | l :: ls, acc =>
    if startsWithS headP l.text then subCountsAux headP ls (0 :: acc)
    else if startsWithS "- " l.text then
      subCountsAux headP ls (match acc with | [] => [] | x :: t => (x + 1) :: t)
    else subCountsAux headP ls acc

def subCounts (headP : String) (ls : List TextLine) : List ℕ := subCountsAux headP ls []

/-- The colour program's point rule `^\s*\d+\.\d+\s`, on the first token of a line. -/
def isDecimalTok (s : String) : Bool :=
  match s.toList.splitOn '.' with
  | [a, b] => allDigitsL a && allDigitsL b
  | _ => false

/-- A five-place decimal token as a natural number in units of `10^-5` (the compilation's columns). -/
def fivePlaces (s : String) : Option ℕ :=
  match s.toList.splitOn '.' with
  | [a, b] => if allDigitsL a && allDigitsL b && b.length == 5 then some (natOfDigitsL (a ++ b)) else none
  | _ => none

/-- The charge cell of the frozen list in thirds of the proton unit. -/
def thirds : String → Option ℤ
  | "-2" => some (-6) | "-1" => some (-3) | "-2/3" => some (-2) | "-1/3" => some (-1)
  | "0" => some 0 | "+1/3" => some 1 | "+2/3" => some 2 | "+1" => some 3 | "+2" => some 6
  | _ => none

/-- The roster lines named by a key cell (`H<line>`, or several separated by `, `). -/
def keyGroups (k : String) : List ℕ :=
  ((k.toList.splitOn ',').map (fun w => w.filter (· != ' '))).filterMap (fun w =>
    match w with
    | 'H' :: t => if allDigitsL t then some (natOfDigitsL t) else none
    | _ => none)

end Pilot.MF.Data

/-! ## `coleman_glashow_goal` (I.TEST, I273 (contract B4 I.TEST row: 'Coleman-Glashow residual -0.0633325 MeV from direct differences'))

Source: work/III-pat-in.md line 273 (the Coleman-Glashow row of the table 'Relations among the energies'). Evidence: `evidence/III-pat/properties_baryons.md`. Label: IMPORT (evaluated: PDG OUR FIT / OUR AVERAGE; contract B2 MET, DATA: 'evaluations and classifications IMPORT'). -/

namespace Pilot.Instance.ColemanGlashow
open Pilot.MF.Data

/-- S020D, FC (mass(Sigma-)-mass(Sigma+), the 'Summary value' line of value type FC (source: 'S020D (FC)')): the summary value field at `evidence/III-pat/properties_baryons.md` line 979 (entry header line 978), verbatim. -/
def dSigma_text : String := "8.08+-0.08 MeV"
/-- S020D value, transcribed from `dSigma_text` (checked in Lean below). -/
def dSigma_value : ℚ := decQ (808, 2)
def dSigma_errUp : ℚ := decQ (8, 2)
def dSigma_errDown : ℚ := decQ (8, 2)

theorem dSigma_text_parses : parsePM dSigma_text = some ((808, 2), (8, 2), (8, 2)) := by decide +kernel

/-- S017D, AC (mass(n)-mass(p), the 'Summary value' line of value type AC (source: 'S017D (AC)')): the summary value field at `evidence/III-pat/properties_baryons.md` line 367 (entry header line 366), verbatim. -/
def dN_text : String := "1.2933325+-0.0000004 MeV"
/-- S017D value, transcribed from `dN_text` (checked in Lean below). -/
def dN_value : ℚ := decQ (12933325, 7)
def dN_errUp : ℚ := decQ (4, 7)
def dN_errDown : ℚ := decQ (4, 7)

theorem dN_text_parses : parsePM dN_text = some ((12933325, 7), (4, 7), (4, 7)) := by decide +kernel

/-- S023D, FC (mass(Xi-)-mass(Xi0), the 'Summary value' line of value type FC (source: 'S023D (FC)')): the summary value field at `evidence/III-pat/properties_baryons.md` line 1078 (entry header line 1076), verbatim. -/
def dXi_text : String := "6.85+-0.21 MeV"
/-- S023D value, transcribed from `dXi_text` (checked in Lean below). -/
def dXi_value : ℚ := decQ (685, 2)
def dXi_errUp : ℚ := decQ (21, 2)
def dXi_errDown : ℚ := decQ (21, 2)

theorem dXi_text_parses : parsePM dXi_text = some ((685, 2), (21, 2), (21, 2)) := by decide +kernel

end Pilot.Instance.ColemanGlashow

/-- **Closure** of `coleman_glashow_goal` on the evaluated listing values (IMPORT): the printed summary values of S020D (FC), S017D (AC), S023D (FC) give the combination `-0.0633325` MeV and the error sum `0.2900004` MeV (I273). -/
theorem Pilot.Closed.coleman_glashow_goal_closed :
    Patterns.Finite.Targets.coleman_glashow_goal Pilot.Instance.ColemanGlashow.dSigma_value Pilot.Instance.ColemanGlashow.dN_value Pilot.Instance.ColemanGlashow.dXi_value
      Pilot.Instance.ColemanGlashow.dSigma_errUp Pilot.Instance.ColemanGlashow.dN_errUp Pilot.Instance.ColemanGlashow.dXi_errUp := by
  unfold Patterns.Finite.Targets.coleman_glashow_goal
  simp only [Pilot.Instance.ColemanGlashow.dSigma_value, Pilot.Instance.ColemanGlashow.dN_value, Pilot.Instance.ColemanGlashow.dXi_value, Pilot.Instance.ColemanGlashow.dSigma_errUp, Pilot.Instance.ColemanGlashow.dN_errUp,
    Pilot.Instance.ColemanGlashow.dXi_errUp, Pilot.MF.Data.decQ]
  norm_num

/-- The three errors are symmetric as printed (`+-`). -/
theorem Pilot.MF.Check.coleman_glashow_symmetric_errors :
    Pilot.Instance.ColemanGlashow.dSigma_errUp = Pilot.Instance.ColemanGlashow.dSigma_errDown ∧ Pilot.Instance.ColemanGlashow.dN_errUp = Pilot.Instance.ColemanGlashow.dN_errDown ∧ Pilot.Instance.ColemanGlashow.dXi_errUp = Pilot.Instance.ColemanGlashow.dXi_errDown := by
  simp [Pilot.Instance.ColemanGlashow.dSigma_errUp, Pilot.Instance.ColemanGlashow.dSigma_errDown, Pilot.Instance.ColemanGlashow.dN_errUp, Pilot.Instance.ColemanGlashow.dN_errDown, Pilot.Instance.ColemanGlashow.dXi_errUp, Pilot.Instance.ColemanGlashow.dXi_errDown]

/-- I273 also prints `0.22472` MeV 'under independent input errors': the root sum of squares of the three printed errors rounds to it (strict bracket at the printed place). -/
theorem Pilot.MF.Check.coleman_glashow_quadrature :
    |Real.sqrt (((Pilot.Instance.ColemanGlashow.dSigma_errUp : ℝ))^2 + ((Pilot.Instance.ColemanGlashow.dN_errUp : ℝ))^2 + ((Pilot.Instance.ColemanGlashow.dXi_errUp : ℝ))^2) - 0.22472| < 5 / 10^6 := by
  simp only [Pilot.Instance.ColemanGlashow.dSigma_errUp, Pilot.Instance.ColemanGlashow.dN_errUp, Pilot.Instance.ColemanGlashow.dXi_errUp, Pilot.MF.Data.decQ]
  push_cast
  rw [abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]
    norm_num
  · rw [sub_lt_comm, Real.lt_sqrt (by norm_num)]
    norm_num

/-! ## `sigma_c_spacing_goal` (I.TEST, I272)

Source: work/III-pat-in.md line 272 (D_{++}+D_0-2D_+ = 2.420^{+0.173}_{-0.333} MeV using B104D13 and B104D14) and line 280 ('For the second charmed expression use D_{++}-D_0-2(D_+-D_0)=0.220-2(-1.10)'). Evidence: `evidence/III-pat/properties_baryons.md`. Label: IMPORT (evaluated: PDG OUR FIT). -/

namespace Pilot.Instance.SigmaC
open Pilot.MF.Data

/-- B104D13, FC (mass(Sigma_c(2455)++)-mass(Sigma_c(2455)0) = D_{++}-D_0): the summary value field at `evidence/III-pat/properties_baryons.md` line 1994 (entry header line 1993), verbatim. -/
def B104D13_text : String := "0.220+-0.013 MeV"
/-- B104D13 value, transcribed from `B104D13_text` (checked in Lean below). -/
def B104D13_value : ℚ := decQ (220, 3)
def B104D13_errUp : ℚ := decQ (13, 3)
def B104D13_errDown : ℚ := decQ (13, 3)

theorem B104D13_text_parses : parsePM B104D13_text = some ((220, 3), (13, 3), (13, 3)) := by decide +kernel

/-- B104D14, FC (mass(Sigma_c(2455)+)-mass(Sigma_c(2455)0) = D_+-D_0): the summary value field at `evidence/III-pat/properties_baryons.md` line 2008 (entry header line 2007), verbatim. -/
def B104D14_text : String := "-1.10+0.16-0.08 MeV"
/-- B104D14 value, transcribed from `B104D14_text` (checked in Lean below). -/
def B104D14_value : ℚ := decQ (-110, 2)
def B104D14_errUp : ℚ := decQ (16, 2)
def B104D14_errDown : ℚ := decQ (8, 2)

theorem B104D14_text_parses : parsePM B104D14_text = some ((-110, 2), (16, 2), (8, 2)) := by decide +kernel

end Pilot.Instance.SigmaC

/-- The instance of `sigma_c_spacing_goal`: the two terms of the source's own expression (I280) `D_{++} - D_0 - 2(D_+ - D_0) = 0.220 - 2(-1.10)`: `d13 := B104D13 = D_{++} - D_0`, `d14 := -2 B104D14 = -2 (D_+ - D_0)`. -/
def Pilot.Instance.SigmaC.d13 : ℚ := Pilot.Instance.SigmaC.B104D13_value
def Pilot.Instance.SigmaC.d14 : ℚ := -2 * Pilot.Instance.SigmaC.B104D14_value

/-- **Closure** of `sigma_c_spacing_goal` on the evaluated listing values (IMPORT): `D_{++} + D_0 - 2D_+ = 2.420` MeV (I272) as the sum of the source's two terms (I280). -/
theorem Pilot.Closed.sigma_c_spacing_goal_closed :
    Patterns.Finite.Targets.sigma_c_spacing_goal Pilot.Instance.SigmaC.d13 Pilot.Instance.SigmaC.d14 := by
  unfold Patterns.Finite.Targets.sigma_c_spacing_goal
  simp only [Pilot.Instance.SigmaC.d13, Pilot.Instance.SigmaC.d14, Pilot.Instance.SigmaC.B104D13_value, Pilot.Instance.SigmaC.B104D14_value,
    Pilot.MF.Data.decQ]
  norm_num

/-- **Finding (rule 9).** With the literal entries `(d13, d14) := (B104D13, B104D14)`, which the frozen parameter names suggest, the frozen statement is false: `0.220 + (-1.10) = -0.88`. -/
theorem Pilot.MF.Check.sigma_c_literal_entries_fail :
    ¬ Patterns.Finite.Targets.sigma_c_spacing_goal Pilot.Instance.SigmaC.B104D13_value Pilot.Instance.SigmaC.B104D14_value := by
  unfold Patterns.Finite.Targets.sigma_c_spacing_goal
  simp only [Pilot.Instance.SigmaC.B104D13_value, Pilot.Instance.SigmaC.B104D14_value, Pilot.MF.Data.decQ]
  norm_num

/-- I272's errors `+0.173, -0.333` MeV are the conservative bounds of `B104D13 - 2 B104D14`: `0.013 + 2(0.08)` and `0.013 + 2(0.16)` (B104D14 is `-1.10 +0.16 -0.08`). -/
theorem Pilot.MF.Check.sigma_c_errors :
    Pilot.Instance.SigmaC.B104D13_errUp + 2 * Pilot.Instance.SigmaC.B104D14_errDown = 173 / 1000 ∧
    Pilot.Instance.SigmaC.B104D13_errDown + 2 * Pilot.Instance.SigmaC.B104D14_errUp = 333 / 1000 := by
  simp only [Pilot.Instance.SigmaC.B104D13_errUp, Pilot.Instance.SigmaC.B104D13_errDown, Pilot.Instance.SigmaC.B104D14_errUp, Pilot.Instance.SigmaC.B104D14_errDown,
    Pilot.MF.Data.decQ]
  norm_num

/-! ## `colour_census_goal` (V.C, C39-312, C673-675)

Source: work/III-pat-col.md lines 183 (1,400 points, 45 series, 876 EXCLSUM 19), 220 (16 peak points from 91.034 to 91.294 GeV), 252 (nine S009T lines), 299 (218 S027 lines across S027C, D, FR, F and RHO), and the colour program lines 546-662 with its output lines 674-675. Label: counts DERIVED on the files; the compiled R values IMPORT as reductions, the listing lines IMPORT (evaluations) with their experiments OBSERVED at source (C183, C474-478). -/

namespace Pilot.Instance.ColourCensus
open Pilot.MF.Data

/-- One line of the ratio compilation: line number, first token, fourth token (R), first quoted field with trailing blanks removed, and the first and fourth tokens as numbers in units of `10^-5` (0 when not a five-place decimal). -/
structure RLine where
  line : ℕ
  tok : String
  rtok : String
  series : String
  ecm : ℕ
  r : ℕ
  deriving DecidableEq

/-- Every line of `evidence/III-pat/R_ratio_compilation.dat` that is not blank and does not begin with `*` (1485 lines; such a line cannot match the point rule, whose first non-blank character is a digit). -/
def rFile_0 : List RLine := [
  ⟨53, "0.30000", "0.01996", "EXCLSUM 19", 30000, 1996⟩,
  ⟨54, "0.31500", "0.03788", "EXCLSUM 19", 31500, 3788⟩,
  ⟨55, "0.32500", "0.05454", "EXCLSUM 19", 32500, 5454⟩,
  ⟨56, "0.33500", "0.06390", "EXCLSUM 19", 33500, 6390⟩,
  ⟨57, "0.34500", "0.08552", "EXCLSUM 19", 34500, 8552⟩,
  ⟨58, "0.35500", "0.10805", "EXCLSUM 19", 35500, 10805⟩,
  ⟨59, "0.36500", "0.12097", "EXCLSUM 19", 36500, 12097⟩,
  ⟨60, "0.37500", "0.13737", "EXCLSUM 19", 37500, 13737⟩,
  ⟨61, "0.38500", "0.16656", "EXCLSUM 19", 38500, 16656⟩,
  ⟨62, "0.39500", "0.17188", "EXCLSUM 19", 39500, 17188⟩,
  ⟨63, "0.40500", "0.21923", "EXCLSUM 19", 40500, 21923⟩,
  ⟨64, "0.41500", "0.22080", "EXCLSUM 19", 41500, 22080⟩,
  ⟨65, "0.42500", "0.26089", "EXCLSUM 19", 42500, 26089⟩,
  ⟨66, "0.43500", "0.27425", "EXCLSUM 19", 43500, 27425⟩,
  ⟨67, "0.44500", "0.31145", "EXCLSUM 19", 44500, 31145⟩,
  ⟨68, "0.45500", "0.32066", "EXCLSUM 19", 45500, 32066⟩,
  ⟨69, "0.46500", "0.35802", "EXCLSUM 19", 46500, 35802⟩,
  ⟨70, "0.47500", "0.40007", "EXCLSUM 19", 47500, 40007⟩,
  ⟨71, "0.48500", "0.44722", "EXCLSUM 19", 48500, 44722⟩,
  ⟨72, "0.49500", "0.47373", "EXCLSUM 19", 49500, 47373⟩,
  ⟨73, "0.50100", "0.47419", "EXCLSUM 19", 50100, 47419⟩,
  ⟨74, "0.50300", "0.48409", "EXCLSUM 19", 50300, 48409⟩,
  ⟨75, "0.50500", "0.51187", "EXCLSUM 19", 50500, 51187⟩,
  ⟨76, "0.50700", "0.49687", "EXCLSUM 19", 50700, 49687⟩,
  ⟨77, "0.50900", "0.51215", "EXCLSUM 19", 50900, 51215⟩,
  ⟨78, "0.51100", "0.51889", "EXCLSUM 19", 51100, 51889⟩,
  ⟨79, "0.51300", "0.55082", "EXCLSUM 19", 51300, 55082⟩,
  ⟨80, "0.51500", "0.56936", "EXCLSUM 19", 51500, 56936⟩,
  ⟨81, "0.51700", "0.55127", "EXCLSUM 19", 51700, 55127⟩,
  ⟨82, "0.51900", "0.57175", "EXCLSUM 19", 51900, 57175⟩,
  ⟨83, "0.52100", "0.54646", "EXCLSUM 19", 52100, 54646⟩,
  ⟨84, "0.52300", "0.59188", "EXCLSUM 19", 52300, 59188⟩,
  ⟨85, "0.52500", "0.63063", "EXCLSUM 19", 52500, 63063⟩,
  ⟨86, "0.52700", "0.60042", "EXCLSUM 19", 52700, 60042⟩,
  ⟨87, "0.52900", "0.63604", "EXCLSUM 19", 52900, 63604⟩,
  ⟨88, "0.53100", "0.62279", "EXCLSUM 19", 53100, 62279⟩,
  ⟨89, "0.53300", "0.66245", "EXCLSUM 19", 53300, 66245⟩,
  ⟨90, "0.53500", "0.68070", "EXCLSUM 19", 53500, 68070⟩,
  ⟨91, "0.53700", "0.69929", "EXCLSUM 19", 53700, 69929⟩,
  ⟨92, "0.53900", "0.69538", "EXCLSUM 19", 53900, 69538⟩,
  ⟨93, "0.54100", "0.71875", "EXCLSUM 19", 54100, 71875⟩,
  ⟨94, "0.54300", "0.76322", "EXCLSUM 19", 54300, 76322⟩,
  ⟨95, "0.54500", "0.72971", "EXCLSUM 19", 54500, 72971⟩,
  ⟨96, "0.54700", "0.78741", "EXCLSUM 19", 54700, 78741⟩,
  ⟨97, "0.54900", "0.78478", "EXCLSUM 19", 54900, 78478⟩,
  ⟨98, "0.55100", "0.79990", "EXCLSUM 19", 55100, 79990⟩,
  ⟨99, "0.55300", "0.80795", "EXCLSUM 19", 55300, 80795⟩,
  ⟨100, "0.55500", "0.83709", "EXCLSUM 19", 55500, 83709⟩,
  ⟨101, "0.55700", "0.83445", "EXCLSUM 19", 55700, 83445⟩,
  ⟨102, "0.55900", "0.81611", "EXCLSUM 19", 55900, 81611⟩,
  ⟨103, "0.56100", "0.87826", "EXCLSUM 19", 56100, 87826⟩,
  ⟨104, "0.56300", "0.88908", "EXCLSUM 19", 56300, 88908⟩,
  ⟨105, "0.56500", "0.90453", "EXCLSUM 19", 56500, 90453⟩,
  ⟨106, "0.56700", "0.88714", "EXCLSUM 19", 56700, 88714⟩,
  ⟨107, "0.56900", "0.96011", "EXCLSUM 19", 56900, 96011⟩,
  ⟨108, "0.57100", "0.93175", "EXCLSUM 19", 57100, 93175⟩,
  ⟨109, "0.57300", "0.93487", "EXCLSUM 19", 57300, 93487⟩,
  ⟨110, "0.57500", "0.97465", "EXCLSUM 19", 57500, 97465⟩,
  ⟨111, "0.57700", "1.03662", "EXCLSUM 19", 57700, 103662⟩,
  ⟨112, "0.57900", "0.98600", "EXCLSUM 19", 57900, 98600⟩,
  ⟨113, "0.58100", "1.04375", "EXCLSUM 19", 58100, 104375⟩,
  ⟨114, "0.58300", "1.05238", "EXCLSUM 19", 58300, 105238⟩,
  ⟨115, "0.58500", "1.09225", "EXCLSUM 19", 58500, 109225⟩,
  ⟨116, "0.58700", "1.11562", "EXCLSUM 19", 58700, 111562⟩,
  ⟨117, "0.58900", "1.11637", "EXCLSUM 19", 58900, 111637⟩,
  ⟨118, "0.59100", "1.10732", "EXCLSUM 19", 59100, 110732⟩,
  ⟨119, "0.59300", "1.17756", "EXCLSUM 19", 59300, 117756⟩,
  ⟨120, "0.59500", "1.22476", "EXCLSUM 19", 59500, 122476⟩,
  ⟨121, "0.59700", "1.28594", "EXCLSUM 19", 59700, 128594⟩,
  ⟨122, "0.59900", "1.30457", "EXCLSUM 19", 59900, 130457⟩,
  ⟨123, "0.59986", "1.30741", "EXCLSUM 19", 59986, 130741⟩,
  ⟨124, "0.60000", "1.30774", "EXCLSUM 19", 60000, 130774⟩,
  ⟨125, "0.60100", "1.31014", "EXCLSUM 19", 60100, 131014⟩,
  ⟨126, "0.60300", "1.36104", "EXCLSUM 19", 60300, 136104⟩,
  ⟨127, "0.60500", "1.41544", "EXCLSUM 19", 60500, 141544⟩,
  ⟨128, "0.60700", "1.39628", "EXCLSUM 19", 60700, 139628⟩,
  ⟨129, "0.60900", "1.44296", "EXCLSUM 19", 60900, 144296⟩,
  ⟨130, "0.61100", "1.48429", "EXCLSUM 19", 61100, 148429⟩,
  ⟨131, "0.61250", "1.51113", "EXCLSUM 19", 61250, 151113⟩,
  ⟨132, "0.61300", "1.52006", "EXCLSUM 19", 61300, 152006⟩,
  ⟨133, "0.61500", "1.52378", "EXCLSUM 19", 61500, 152378⟩,
  ⟨134, "0.61700", "1.57654", "EXCLSUM 19", 61700, 157654⟩,
  ⟨135, "0.61900", "1.61574", "EXCLSUM 19", 61900, 161574⟩,
  ⟨136, "0.62100", "1.69114", "EXCLSUM 19", 62100, 169114⟩,
  ⟨137, "0.62300", "1.71284", "EXCLSUM 19", 62300, 171284⟩,
  ⟨138, "0.62500", "1.71641", "EXCLSUM 19", 62500, 171641⟩,
  ⟨139, "0.62700", "1.80991", "EXCLSUM 19", 62700, 180991⟩,
  ⟨140, "0.62900", "1.83342", "EXCLSUM 19", 62900, 183342⟩,
  ⟨141, "0.63000", "1.88104", "EXCLSUM 19", 63000, 188104⟩,
  ⟨142, "0.63100", "1.92859", "EXCLSUM 19", 63100, 192859⟩,
  ⟨143, "0.63300", "1.95450", "EXCLSUM 19", 63300, 195450⟩,
  ⟨144, "0.63500", "2.02122", "EXCLSUM 19", 63500, 202122⟩,
  ⟨145, "0.63700", "2.05947", "EXCLSUM 19", 63700, 205947⟩,
  ⟨146, "0.63750", "2.04362", "EXCLSUM 19", 63750, 204362⟩,
  ⟨147, "0.63900", "1.99607", "EXCLSUM 19", 63900, 199607⟩,
  ⟨148, "0.64100", "2.14326", "EXCLSUM 19", 64100, 214326⟩,
  ⟨149, "0.64300", "2.21518", "EXCLSUM 19", 64300, 221518⟩,
  ⟨150, "0.64500", "2.24829", "EXCLSUM 19", 64500, 224829⟩,
  ⟨151, "0.64700", "2.26354", "EXCLSUM 19", 64700, 226354⟩,
  ⟨152, "0.64900", "2.43267", "EXCLSUM 19", 64900, 243267⟩
]

def rFile_1 : List RLine := [
  ⟨153, "0.65100", "2.47453", "EXCLSUM 19", 65100, 247453⟩,
  ⟨154, "0.65300", "2.51655", "EXCLSUM 19", 65300, 251655⟩,
  ⟨155, "0.65500", "2.56866", "EXCLSUM 19", 65500, 256866⟩,
  ⟨156, "0.65700", "2.60165", "EXCLSUM 19", 65700, 260165⟩,
  ⟨157, "0.65900", "2.74702", "EXCLSUM 19", 65900, 274702⟩,
  ⟨158, "0.66000", "2.71407", "EXCLSUM 19", 66000, 271407⟩,
  ⟨159, "0.66100", "2.67970", "EXCLSUM 19", 66100, 267970⟩,
  ⟨160, "0.66300", "2.85659", "EXCLSUM 19", 66300, 285659⟩,
  ⟨161, "0.66500", "2.93779", "EXCLSUM 19", 66500, 293779⟩,
  ⟨162, "0.66700", "3.01885", "EXCLSUM 19", 66700, 301885⟩,
  ⟨163, "0.66900", "3.04340", "EXCLSUM 19", 66900, 304340⟩,
  ⟨164, "0.67100", "3.14303", "EXCLSUM 19", 67100, 314303⟩,
  ⟨165, "0.67300", "3.35463", "EXCLSUM 19", 67300, 335463⟩,
  ⟨166, "0.67500", "3.39357", "EXCLSUM 19", 67500, 339357⟩,
  ⟨167, "0.67700", "3.45249", "EXCLSUM 19", 67700, 345249⟩,
  ⟨168, "0.67900", "3.59710", "EXCLSUM 19", 67900, 359710⟩,
  ⟨169, "0.68100", "3.74162", "EXCLSUM 19", 68100, 374162⟩,
  ⟨170, "0.68300", "3.74033", "EXCLSUM 19", 68300, 374033⟩,
  ⟨171, "0.68500", "3.95339", "EXCLSUM 19", 68500, 395339⟩,
  ⟨172, "0.68700", "4.05615", "EXCLSUM 19", 68700, 405615⟩,
  ⟨173, "0.68750", "4.05878", "EXCLSUM 19", 68750, 405878⟩,
  ⟨174, "0.68900", "4.06670", "EXCLSUM 19", 68900, 406670⟩,
  ⟨175, "0.69000", "4.16172", "EXCLSUM 19", 69000, 416172⟩,
  ⟨176, "0.69100", "4.26096", "EXCLSUM 19", 69100, 426096⟩,
  ⟨177, "0.69300", "4.37931", "EXCLSUM 19", 69300, 437931⟩,
  ⟨178, "0.69500", "4.54532", "EXCLSUM 19", 69500, 454532⟩,
  ⟨179, "0.69700", "4.67936", "EXCLSUM 19", 69700, 467936⟩,
  ⟨180, "0.69900", "4.77467", "EXCLSUM 19", 69900, 477467⟩,
  ⟨181, "0.70100", "4.83225", "EXCLSUM 19", 70100, 483225⟩,
  ⟨182, "0.70300", "5.07293", "EXCLSUM 19", 70300, 507293⟩,
  ⟨183, "0.70500", "5.10438", "EXCLSUM 19", 70500, 510438⟩,
  ⟨184, "0.70700", "5.33034", "EXCLSUM 19", 70700, 533034⟩,
  ⟨185, "0.70900", "5.33230", "EXCLSUM 19", 70900, 533230⟩,
  ⟨186, "0.71100", "5.65051", "EXCLSUM 19", 71100, 565051⟩,
  ⟨187, "0.71300", "5.77740", "EXCLSUM 19", 71300, 577740⟩,
  ⟨188, "0.71500", "5.83602", "EXCLSUM 19", 71500, 583602⟩,
  ⟨189, "0.71700", "6.15487", "EXCLSUM 19", 71700, 615487⟩,
  ⟨190, "0.71900", "6.22023", "EXCLSUM 19", 71900, 622023⟩,
  ⟨191, "0.72000", "6.26610", "EXCLSUM 19", 72000, 626610⟩,
  ⟨192, "0.72100", "6.31281", "EXCLSUM 19", 72100, 631281⟩,
  ⟨193, "0.72300", "6.61925", "EXCLSUM 19", 72300, 661925⟩,
  ⟨194, "0.72500", "6.59411", "EXCLSUM 19", 72500, 659411⟩,
  ⟨195, "0.72700", "6.81976", "EXCLSUM 19", 72700, 681976⟩,
  ⟨196, "0.72900", "6.92050", "EXCLSUM 19", 72900, 692050⟩,
  ⟨197, "0.73100", "7.15723", "EXCLSUM 19", 73100, 715723⟩,
  ⟨198, "0.73300", "7.33926", "EXCLSUM 19", 73300, 733926⟩,
  ⟨199, "0.73500", "7.45647", "EXCLSUM 19", 73500, 745647⟩,
  ⟨200, "0.73700", "7.62649", "EXCLSUM 19", 73700, 762649⟩,
  ⟨201, "0.73750", "7.66359", "EXCLSUM 19", 73750, 766359⟩,
  ⟨202, "0.73900", "7.77489", "EXCLSUM 19", 73900, 777489⟩,
  ⟨203, "0.74100", "8.00112", "EXCLSUM 19", 74100, 800112⟩,
  ⟨204, "0.74300", "8.08463", "EXCLSUM 19", 74300, 808463⟩,
  ⟨205, "0.74500", "8.13919", "EXCLSUM 19", 74500, 813919⟩,
  ⟨206, "0.74700", "8.27496", "EXCLSUM 19", 74700, 827496⟩,
  ⟨207, "0.74900", "8.48143", "EXCLSUM 19", 74900, 848143⟩,
  ⟨208, "0.74979", "8.49020", "EXCLSUM 19", 74979, 849020⟩,
  ⟨209, "0.75000", "8.49061", "EXCLSUM 19", 75000, 849061⟩,
  ⟨210, "0.75020", "8.49035", "EXCLSUM 19", 75020, 849035⟩,
  ⟨211, "0.75026", "8.49981", "EXCLSUM 19", 75026, 849981⟩,
  ⟨212, "0.75040", "8.52212", "EXCLSUM 19", 75040, 852212⟩,
  ⟨213, "0.75100", "8.53759", "EXCLSUM 19", 75100, 853759⟩,
  ⟨214, "0.75300", "8.64191", "EXCLSUM 19", 75300, 864191⟩,
  ⟨215, "0.75500", "8.89182", "EXCLSUM 19", 75500, 889182⟩,
  ⟨216, "0.75700", "8.78532", "EXCLSUM 19", 75700, 878532⟩,
  ⟨217, "0.75900", "8.82132", "EXCLSUM 19", 75900, 882132⟩,
  ⟨218, "0.75979", "8.90658", "EXCLSUM 19", 75979, 890658⟩,
  ⟨219, "0.76000", "9.00623", "EXCLSUM 19", 76000, 900623⟩,
  ⟨220, "0.76018", "9.09170", "EXCLSUM 19", 76018, 909170⟩,
  ⟨221, "0.76029", "9.02275", "EXCLSUM 19", 76029, 902275⟩,
  ⟨222, "0.76040", "8.95407", "EXCLSUM 19", 76040, 895407⟩,
  ⟨223, "0.76100", "9.02736", "EXCLSUM 19", 76100, 902736⟩,
  ⟨224, "0.76300", "9.18942", "EXCLSUM 19", 76300, 918942⟩,
  ⟨225, "0.76379", "9.18312", "EXCLSUM 19", 76379, 918312⟩,
  ⟨226, "0.76400", "9.20454", "EXCLSUM 19", 76400, 920454⟩,
  ⟨227, "0.76417", "9.22179", "EXCLSUM 19", 76417, 922179⟩,
  ⟨228, "0.76431", "9.20239", "EXCLSUM 19", 76431, 920239⟩,
  ⟨229, "0.76440", "9.19025", "EXCLSUM 19", 76440, 919025⟩,
  ⟨230, "0.76500", "9.23096", "EXCLSUM 19", 76500, 923096⟩,
  ⟨231, "0.76700", "9.53756", "EXCLSUM 19", 76700, 953756⟩,
  ⟨232, "0.76900", "9.71129", "EXCLSUM 19", 76900, 971129⟩,
  ⟨233, "0.76979", "9.75140", "EXCLSUM 19", 76979, 975140⟩,
  ⟨234, "0.77000", "9.97575", "EXCLSUM 19", 77000, 997575⟩,
  ⟨235, "0.77011", "10.09346", "EXCLSUM 19", 77011, 1009346⟩,
  ⟨236, "0.77040", "9.94844", "EXCLSUM 19", 77040, 994844⟩,
  ⟨237, "0.77100", "10.08257", "EXCLSUM 19", 77100, 1008257⟩,
  ⟨238, "0.77300", "10.84473", "EXCLSUM 19", 77300, 1084473⟩,
  ⟨239, "0.77320", "10.90271", "EXCLSUM 19", 77320, 1090271⟩,
  ⟨240, "0.77379", "11.10562", "EXCLSUM 19", 77379, 1110562⟩,
  ⟨241, "0.77400", "11.13879", "EXCLSUM 19", 77400, 1113879⟩,
  ⟨242, "0.77438", "11.19869", "EXCLSUM 19", 77438, 1119869⟩,
  ⟨243, "0.77440", "11.48880", "EXCLSUM 19", 77440, 1148880⟩,
  ⟨244, "0.77500", "11.99639", "EXCLSUM 19", 77500, 1199639⟩,
  ⟨245, "0.77700", "13.41493", "EXCLSUM 19", 77700, 1341493⟩,
  ⟨246, "0.77779", "14.09137", "EXCLSUM 19", 77779, 1409137⟩,
  ⟨247, "0.77786", "14.20696", "EXCLSUM 19", 77786, 1420696⟩,
  ⟨248, "0.77800", "14.44516", "EXCLSUM 19", 77800, 1444516⟩,
  ⟨249, "0.77811", "14.63234", "EXCLSUM 19", 77811, 1463234⟩,
  ⟨250, "0.77817", "14.87552", "EXCLSUM 19", 77817, 1487552⟩,
  ⟨251, "0.77820", "14.86716", "EXCLSUM 19", 77820, 1486716⟩,
  ⟨252, "0.77840", "15.07202", "EXCLSUM 19", 77840, 1507202⟩
]

def rFile_2 : List RLine := [
  ⟨253, "0.77900", "15.98989", "EXCLSUM 19", 77900, 1598989⟩,
  ⟨254, "0.77979", "16.86439", "EXCLSUM 19", 77979, 1686439⟩,
  ⟨255, "0.77990", "17.17831", "EXCLSUM 19", 77990, 1717831⟩,
  ⟨256, "0.78000", "17.32250", "EXCLSUM 19", 78000, 1732250⟩,
  ⟨257, "0.78017", "17.56711", "EXCLSUM 19", 78017, 1756711⟩,
  ⟨258, "0.78020", "17.61109", "EXCLSUM 19", 78020, 1761109⟩,
  ⟨259, "0.78040", "17.88803", "EXCLSUM 19", 78040, 1788803⟩,
  ⟨260, "0.78079", "18.55246", "EXCLSUM 19", 78079, 1855246⟩,
  ⟨261, "0.78100", "18.74289", "EXCLSUM 19", 78100, 1874289⟩,
  ⟨262, "0.78140", "19.02829", "EXCLSUM 19", 78140, 1902829⟩,
  ⟨263, "0.78179", "19.40652", "EXCLSUM 19", 78179, 1940652⟩,
  ⟨264, "0.78180", "19.40276", "EXCLSUM 19", 78180, 1940276⟩,
  ⟨265, "0.78200", "19.30740", "EXCLSUM 19", 78200, 1930740⟩,
  ⟨266, "0.78213", "19.24482", "EXCLSUM 19", 78213, 1924482⟩,
  ⟨267, "0.78223", "18.89385", "EXCLSUM 19", 78223, 1889385⟩,
  ⟨268, "0.78240", "19.31410", "EXCLSUM 19", 78240, 1931410⟩,
  ⟨269, "0.78279", "19.38173", "EXCLSUM 19", 78279, 1938173⟩,
  ⟨270, "0.78290", "19.33374", "EXCLSUM 19", 78290, 1933374⟩,
  ⟨271, "0.78300", "18.82657", "EXCLSUM 19", 78300, 1882657⟩,
  ⟨272, "0.78320", "17.82921", "EXCLSUM 19", 78320, 1782921⟩,
  ⟨273, "0.78325", "17.99187", "EXCLSUM 19", 78325, 1799187⟩,
  ⟨274, "0.78340", "18.47729", "EXCLSUM 19", 78340, 1847729⟩,
  ⟨275, "0.78379", "18.07055", "EXCLSUM 19", 78379, 1807055⟩,
  ⟨276, "0.78400", "17.43640", "EXCLSUM 19", 78400, 1743640⟩,
  ⟨277, "0.78424", "16.71118", "EXCLSUM 19", 78424, 1671118⟩,
  ⟨278, "0.78440", "16.80562", "EXCLSUM 19", 78440, 1680562⟩,
  ⟨279, "0.78500", "15.48124", "EXCLSUM 19", 78500, 1548124⟩,
  ⟨280, "0.78540", "14.74805", "EXCLSUM 19", 78540, 1474805⟩,
  ⟨281, "0.78579", "14.06178", "EXCLSUM 19", 78579, 1406178⟩,
  ⟨282, "0.78587", "13.70546", "EXCLSUM 19", 78587, 1370546⟩,
  ⟨283, "0.78600", "13.12587", "EXCLSUM 19", 78600, 1312587⟩,
  ⟨284, "0.78604", "12.94722", "EXCLSUM 19", 78604, 1294722⟩,
  ⟨285, "0.78618", "13.48717", "EXCLSUM 19", 78618, 1348717⟩,
  ⟨286, "0.78640", "13.04982", "EXCLSUM 19", 78640, 1304982⟩,
  ⟨287, "0.78700", "12.65467", "EXCLSUM 19", 78700, 1265467⟩,
  ⟨288, "0.78900", "11.66384", "EXCLSUM 19", 78900, 1166384⟩,
  ⟨289, "0.78920", "11.54138", "EXCLSUM 19", 78920, 1154138⟩,
  ⟨290, "0.78979", "9.22315", "EXCLSUM 19", 78979, 922315⟩,
  ⟨291, "0.79000", "9.12047", "EXCLSUM 19", 79000, 912047⟩,
  ⟨292, "0.79009", "9.07674", "EXCLSUM 19", 79009, 907674⟩,
  ⟨293, "0.79040", "9.01693", "EXCLSUM 19", 79040, 901693⟩,
  ⟨294, "0.79050", "8.98307", "EXCLSUM 19", 79050, 898307⟩,
  ⟨295, "0.79100", "8.81380", "EXCLSUM 19", 79100, 881380⟩,
  ⟨296, "0.79300", "8.39939", "EXCLSUM 19", 79300, 839939⟩,
  ⟨297, "0.79320", "8.36673", "EXCLSUM 19", 79320, 836673⟩,
  ⟨298, "0.79379", "7.76188", "EXCLSUM 19", 79379, 776188⟩,
  ⟨299, "0.79400", "7.63973", "EXCLSUM 19", 79400, 763973⟩,
  ⟨300, "0.79414", "7.55820", "EXCLSUM 19", 79414, 755820⟩,
  ⟨301, "0.79440", "7.69324", "EXCLSUM 19", 79440, 769324⟩,
  ⟨302, "0.79500", "7.66560", "EXCLSUM 19", 79500, 766560⟩,
  ⟨303, "0.79700", "6.99877", "EXCLSUM 19", 79700, 699877⟩,
  ⟨304, "0.79900", "6.82133", "EXCLSUM 19", 79900, 682133⟩,
  ⟨305, "0.79979", "6.68196", "EXCLSUM 19", 79979, 668196⟩,
  ⟨306, "0.80000", "6.79721", "EXCLSUM 19", 80000, 679721⟩,
  ⟨307, "0.80028", "6.69549", "EXCLSUM 19", 80028, 669549⟩,
  ⟨308, "0.80040", "6.65283", "EXCLSUM 19", 80040, 665283⟩,
  ⟨309, "0.80100", "6.61556", "EXCLSUM 19", 80100, 661556⟩,
  ⟨310, "0.80300", "6.24648", "EXCLSUM 19", 80300, 624648⟩,
  ⟨311, "0.80500", "6.23400", "EXCLSUM 19", 80500, 623400⟩,
  ⟨312, "0.80700", "5.90947", "EXCLSUM 19", 80700, 590947⟩,
  ⟨313, "0.80900", "5.63639", "EXCLSUM 19", 80900, 563639⟩,
  ⟨314, "0.80979", "5.62344", "EXCLSUM 19", 80979, 562344⟩,
  ⟨315, "0.81000", "5.63535", "EXCLSUM 19", 81000, 563535⟩,
  ⟨316, "0.81014", "5.64328", "EXCLSUM 19", 81014, 564328⟩,
  ⟨317, "0.81025", "5.63854", "EXCLSUM 19", 81025, 563854⟩,
  ⟨318, "0.81040", "5.63249", "EXCLSUM 19", 81040, 563249⟩,
  ⟨319, "0.81100", "5.65410", "EXCLSUM 19", 81100, 565410⟩,
  ⟨320, "0.81250", "5.39580", "EXCLSUM 19", 81250, 539580⟩,
  ⟨321, "0.81300", "5.30968", "EXCLSUM 19", 81300, 530968⟩,
  ⟨322, "0.81500", "5.21886", "EXCLSUM 19", 81500, 521886⟩,
  ⟨323, "0.81700", "5.02588", "EXCLSUM 19", 81700, 502588⟩,
  ⟨324, "0.81900", "5.02887", "EXCLSUM 19", 81900, 502887⟩,
  ⟨325, "0.82000", "4.88720", "EXCLSUM 19", 82000, 488720⟩,
  ⟨326, "0.82100", "4.77580", "EXCLSUM 19", 82100, 477580⟩,
  ⟨327, "0.82300", "4.69140", "EXCLSUM 19", 82300, 469140⟩,
  ⟨328, "0.82500", "4.49925", "EXCLSUM 19", 82500, 449925⟩,
  ⟨329, "0.82700", "4.43465", "EXCLSUM 19", 82700, 443465⟩,
  ⟨330, "0.82900", "4.37955", "EXCLSUM 19", 82900, 437955⟩,
  ⟨331, "0.83100", "4.23669", "EXCLSUM 19", 83100, 423669⟩,
  ⟨332, "0.83300", "4.06820", "EXCLSUM 19", 83300, 406820⟩,
  ⟨333, "0.83500", "3.93543", "EXCLSUM 19", 83500, 393543⟩,
  ⟨334, "0.83700", "3.93359", "EXCLSUM 19", 83700, 393359⟩,
  ⟨335, "0.83750", "3.87025", "EXCLSUM 19", 83750, 387025⟩,
  ⟨336, "0.83900", "3.68023", "EXCLSUM 19", 83900, 368023⟩,
  ⟨337, "0.84000", "3.69898", "EXCLSUM 19", 84000, 369898⟩,
  ⟨338, "0.84100", "3.76272", "EXCLSUM 19", 84100, 376272⟩,
  ⟨339, "0.84300", "3.58120", "EXCLSUM 19", 84300, 358120⟩,
  ⟨340, "0.84320", "3.56443", "EXCLSUM 19", 84320, 356443⟩,
  ⟨341, "0.84500", "3.39228", "EXCLSUM 19", 84500, 339228⟩,
  ⟨342, "0.84700", "3.44493", "EXCLSUM 19", 84700, 344493⟩,
  ⟨343, "0.84900", "3.24154", "EXCLSUM 19", 84900, 324154⟩,
  ⟨344, "0.85000", "3.18187", "EXCLSUM 19", 85000, 318187⟩,
  ⟨345, "0.85100", "3.12187", "EXCLSUM 19", 85100, 312187⟩,
  ⟨346, "0.85300", "3.20083", "EXCLSUM 19", 85300, 320083⟩,
  ⟨347, "0.85500", "2.88861", "EXCLSUM 19", 85500, 288861⟩,
  ⟨348, "0.85700", "2.91138", "EXCLSUM 19", 85700, 291138⟩,
  ⟨349, "0.85900", "2.90467", "EXCLSUM 19", 85900, 290467⟩,
  ⟨350, "0.86100", "2.76663", "EXCLSUM 19", 86100, 276663⟩,
  ⟨351, "0.86250", "2.71883", "EXCLSUM 19", 86250, 271883⟩,
  ⟨352, "0.86300", "2.70291", "EXCLSUM 19", 86300, 270291⟩
]

def rFile_3 : List RLine := [
  ⟨353, "0.86500", "2.66632", "EXCLSUM 19", 86500, 266632⟩,
  ⟨354, "0.86700", "2.67004", "EXCLSUM 19", 86700, 267004⟩,
  ⟨355, "0.86900", "2.51464", "EXCLSUM 19", 86900, 251464⟩,
  ⟨356, "0.87000", "2.50678", "EXCLSUM 19", 87000, 250678⟩,
  ⟨357, "0.87100", "2.49883", "EXCLSUM 19", 87100, 249883⟩,
  ⟨358, "0.87300", "2.38501", "EXCLSUM 19", 87300, 238501⟩,
  ⟨359, "0.87500", "2.32408", "EXCLSUM 19", 87500, 232408⟩,
  ⟨360, "0.87700", "2.31197", "EXCLSUM 19", 87700, 231197⟩,
  ⟨361, "0.87900", "2.30167", "EXCLSUM 19", 87900, 230167⟩,
  ⟨362, "0.88000", "2.20818", "EXCLSUM 19", 88000, 220818⟩,
  ⟨363, "0.88100", "2.14790", "EXCLSUM 19", 88100, 214790⟩,
  ⟨364, "0.88300", "2.26898", "EXCLSUM 19", 88300, 226898⟩,
  ⟨365, "0.88500", "2.04653", "EXCLSUM 19", 88500, 204653⟩,
  ⟨366, "0.88700", "2.05349", "EXCLSUM 19", 88700, 205349⟩,
  ⟨367, "0.88750", "2.04273", "EXCLSUM 19", 88750, 204273⟩,
  ⟨368, "0.88900", "2.01046", "EXCLSUM 19", 88900, 201046⟩,
  ⟨369, "0.89000", "1.96044", "EXCLSUM 19", 89000, 196044⟩,
  ⟨370, "0.89100", "1.91048", "EXCLSUM 19", 89100, 191048⟩,
  ⟨371, "0.89300", "1.92098", "EXCLSUM 19", 89300, 192098⟩,
  ⟨372, "0.89320", "1.92030", "EXCLSUM 19", 89320, 192030⟩,
  ⟨373, "0.89500", "1.91801", "EXCLSUM 19", 89500, 191801⟩,
  ⟨374, "0.89700", "1.79496", "EXCLSUM 19", 89700, 179496⟩,
  ⟨375, "0.89900", "1.85556", "EXCLSUM 19", 89900, 185556⟩,
  ⟨376, "0.90100", "1.78479", "EXCLSUM 19", 90100, 178479⟩,
  ⟨377, "0.90300", "1.68986", "EXCLSUM 19", 90300, 168986⟩,
  ⟨378, "0.90500", "1.73109", "EXCLSUM 19", 90500, 173109⟩,
  ⟨379, "0.90700", "1.67695", "EXCLSUM 19", 90700, 167695⟩,
  ⟨380, "0.90900", "1.58000", "EXCLSUM 19", 90900, 158000⟩,
  ⟨381, "0.91000", "1.59830", "EXCLSUM 19", 91000, 159830⟩,
  ⟨382, "0.91100", "1.61684", "EXCLSUM 19", 91100, 161684⟩,
  ⟨383, "0.91300", "1.55993", "EXCLSUM 19", 91300, 155993⟩,
  ⟨384, "0.91500", "1.48515", "EXCLSUM 19", 91500, 148515⟩,
  ⟨385, "0.91700", "1.51712", "EXCLSUM 19", 91700, 151712⟩,
  ⟨386, "0.91900", "1.44466", "EXCLSUM 19", 91900, 144466⟩,
  ⟨387, "0.92000", "1.45894", "EXCLSUM 19", 92000, 145894⟩,
  ⟨388, "0.92100", "1.51669", "EXCLSUM 19", 92100, 151669⟩,
  ⟨389, "0.92300", "1.46356", "EXCLSUM 19", 92300, 146356⟩,
  ⟨390, "0.92500", "1.38725", "EXCLSUM 19", 92500, 138725⟩,
  ⟨391, "0.92700", "1.38857", "EXCLSUM 19", 92700, 138857⟩,
  ⟨392, "0.92900", "1.36929", "EXCLSUM 19", 92900, 136929⟩,
  ⟨393, "0.93000", "1.33252", "EXCLSUM 19", 93000, 133252⟩,
  ⟨394, "0.93100", "1.29632", "EXCLSUM 19", 93100, 129632⟩,
  ⟨395, "0.93300", "1.34634", "EXCLSUM 19", 93300, 134634⟩,
  ⟨396, "0.93500", "1.26913", "EXCLSUM 19", 93500, 126913⟩,
  ⟨397, "0.93700", "1.21386", "EXCLSUM 19", 93700, 121386⟩,
  ⟨398, "0.93900", "1.25779", "EXCLSUM 19", 93900, 125779⟩,
  ⟨399, "0.94000", "1.23582", "EXCLSUM 19", 94000, 123582⟩,
  ⟨400, "0.94100", "1.20091", "EXCLSUM 19", 94100, 120091⟩,
  ⟨401, "0.94300", "1.18108", "EXCLSUM 19", 94300, 118108⟩,
  ⟨402, "0.94500", "1.11750", "EXCLSUM 19", 94500, 111750⟩,
  ⟨403, "0.94700", "1.15030", "EXCLSUM 19", 94700, 115030⟩,
  ⟨404, "0.94900", "1.19364", "EXCLSUM 19", 94900, 119364⟩,
  ⟨405, "0.95000", "1.15936", "EXCLSUM 19", 95000, 115936⟩,
  ⟨406, "0.95100", "1.11450", "EXCLSUM 19", 95100, 111450⟩,
  ⟨407, "0.95300", "1.17972", "EXCLSUM 19", 95300, 117972⟩,
  ⟨408, "0.95400", "1.12595", "EXCLSUM 19", 95400, 112595⟩,
  ⟨409, "0.95500", "1.07295", "EXCLSUM 19", 95500, 107295⟩,
  ⟨410, "0.95600", "1.07560", "EXCLSUM 19", 95600, 107560⟩,
  ⟨411, "0.95700", "1.08700", "EXCLSUM 19", 95700, 108700⟩,
  ⟨412, "0.95800", "1.10179", "EXCLSUM 19", 95800, 110179⟩,
  ⟨413, "0.95900", "1.10714", "EXCLSUM 19", 95900, 110714⟩,
  ⟨414, "0.96000", "1.07714", "EXCLSUM 19", 96000, 107714⟩,
  ⟨415, "0.96100", "1.04719", "EXCLSUM 19", 96100, 104719⟩,
  ⟨416, "0.96300", "1.04526", "EXCLSUM 19", 96300, 104526⟩,
  ⟨417, "0.96500", "1.03119", "EXCLSUM 19", 96500, 103119⟩,
  ⟨418, "0.96700", "1.03376", "EXCLSUM 19", 96700, 103376⟩,
  ⟨419, "0.96900", "1.03965", "EXCLSUM 19", 96900, 103965⟩,
  ⟨420, "0.97000", "1.02009", "EXCLSUM 19", 97000, 102009⟩,
  ⟨421, "0.97100", "1.00062", "EXCLSUM 19", 97100, 100062⟩,
  ⟨422, "0.97300", "1.04650", "EXCLSUM 19", 97300, 104650⟩,
  ⟨423, "0.97500", "1.03171", "EXCLSUM 19", 97500, 103171⟩,
  ⟨424, "0.97700", "1.00962", "EXCLSUM 19", 97700, 100962⟩,
  ⟨425, "0.97900", "1.02522", "EXCLSUM 19", 97900, 102522⟩,
  ⟨426, "0.98000", "0.99961", "EXCLSUM 19", 98000, 99961⟩,
  ⟨427, "0.98100", "0.96340", "EXCLSUM 19", 98100, 96340⟩,
  ⟨428, "0.98300", "1.00716", "EXCLSUM 19", 98300, 100716⟩,
  ⟨429, "0.98400", "0.94373", "EXCLSUM 19", 98400, 94373⟩,
  ⟨430, "0.98402", "1.00792", "EXCLSUM 19", 98402, 100792⟩,
  ⟨431, "0.98410", "1.00778", "EXCLSUM 19", 98410, 100778⟩,
  ⟨432, "0.98411", "1.00775", "EXCLSUM 19", 98411, 100775⟩,
  ⟨433, "0.98421", "1.00745", "EXCLSUM 19", 98421, 100745⟩,
  ⟨434, "0.98500", "0.94435", "EXCLSUM 19", 98500, 94435⟩,
  ⟨435, "0.98558", "0.96016", "EXCLSUM 19", 98558, 96016⟩,
  ⟨436, "0.98700", "1.00357", "EXCLSUM 19", 98700, 100357⟩,
  ⟨437, "0.98750", "0.98759", "EXCLSUM 19", 98750, 98759⟩,
  ⟨438, "0.98900", "0.94219", "EXCLSUM 19", 98900, 94219⟩,
  ⟨439, "0.99000", "0.97810", "EXCLSUM 19", 99000, 97810⟩,
  ⟨440, "0.99100", "1.01448", "EXCLSUM 19", 99100, 101448⟩,
  ⟨441, "0.99250", "0.98705", "EXCLSUM 19", 99250, 98705⟩,
  ⟨442, "0.99300", "0.97944", "EXCLSUM 19", 99300, 97944⟩,
  ⟨443, "0.99400", "1.01318", "EXCLSUM 19", 99400, 101318⟩,
  ⟨444, "0.99500", "1.06203", "EXCLSUM 19", 99500, 106203⟩,
  ⟨445, "0.99700", "1.14956", "EXCLSUM 19", 99700, 114956⟩,
  ⟨446, "0.99750", "1.16847", "EXCLSUM 19", 99750, 116847⟩,
  ⟨447, "0.99900", "1.25680", "EXCLSUM 19", 99900, 125680⟩,
  ⟨448, "1.00000", "1.32228", "EXCLSUM 19", 100000, 132228⟩,
  ⟨449, "1.00010", "1.32080", "EXCLSUM 19", 100010, 132080⟩,
  ⟨450, "1.00050", "1.31485", "EXCLSUM 19", 100050, 131485⟩,
  ⟨451, "1.00150", "1.22863", "EXCLSUM 19", 100150, 122863⟩,
  ⟨452, "1.00200", "1.25184", "EXCLSUM 19", 100200, 125184⟩
]

def rFile_4 : List RLine := [
  ⟨453, "1.00250", "1.31862", "EXCLSUM 19", 100250, 131862⟩,
  ⟨454, "1.00300", "1.32259", "EXCLSUM 19", 100300, 132259⟩,
  ⟨455, "1.00350", "1.29884", "EXCLSUM 19", 100350, 129884⟩,
  ⟨456, "1.00371", "1.38668", "EXCLSUM 19", 100371, 138668⟩,
  ⟨457, "1.00382", "1.39132", "EXCLSUM 19", 100382, 139132⟩,
  ⟨458, "1.00391", "1.39514", "EXCLSUM 19", 100391, 139514⟩,
  ⟨459, "1.00400", "1.39789", "EXCLSUM 19", 100400, 139789⟩,
  ⟨460, "1.00407", "1.39969", "EXCLSUM 19", 100407, 139969⟩,
  ⟨461, "1.00425", "1.53746", "EXCLSUM 19", 100425, 153746⟩,
  ⟨462, "1.00450", "1.53789", "EXCLSUM 19", 100450, 153789⟩,
  ⟨463, "1.00464", "1.53886", "EXCLSUM 19", 100464, 153886⟩,
  ⟨464, "1.00496", "1.57899", "EXCLSUM 19", 100496, 157899⟩,
  ⟨465, "1.00500", "1.58424", "EXCLSUM 19", 100500, 158424⟩,
  ⟨466, "1.00550", "1.64977", "EXCLSUM 19", 100550, 164977⟩,
  ⟨467, "1.00650", "1.84362", "EXCLSUM 19", 100650, 184362⟩,
  ⟨468, "1.00750", "1.87803", "EXCLSUM 19", 100750, 187803⟩,
  ⟨469, "1.00850", "2.08681", "EXCLSUM 19", 100850, 208681⟩,
  ⟨470, "1.00862", "2.11044", "EXCLSUM 19", 100862, 211044⟩,
  ⟨471, "1.00950", "2.36205", "EXCLSUM 19", 100950, 236205⟩,
  ⟨472, "1.00990", "2.47170", "EXCLSUM 19", 100990, 247170⟩,
  ⟨473, "1.01000", "2.49886", "EXCLSUM 19", 101000, 249886⟩,
  ⟨474, "1.01017", "2.65661", "EXCLSUM 19", 101017, 265661⟩,
  ⟨475, "1.01026", "2.75622", "EXCLSUM 19", 101026, 275622⟩,
  ⟨476, "1.01027", "2.76731", "EXCLSUM 19", 101027, 276731⟩,
  ⟨477, "1.01030", "2.72762", "EXCLSUM 19", 101030, 272762⟩,
  ⟨478, "1.01034", "2.67413", "EXCLSUM 19", 101034, 267413⟩,
  ⟨479, "1.01047", "2.80883", "EXCLSUM 19", 101047, 280883⟩,
  ⟨480, "1.01050", "2.83832", "EXCLSUM 19", 101050, 283832⟩,
  ⟨481, "1.01070", "3.04279", "EXCLSUM 19", 101070, 304279⟩,
  ⟨482, "1.01076", "3.10428", "EXCLSUM 19", 101076, 310428⟩,
  ⟨483, "1.01086", "3.21043", "EXCLSUM 19", 101086, 321043⟩,
  ⟨484, "1.01100", "3.30154", "EXCLSUM 19", 101100, 330154⟩,
  ⟨485, "1.01130", "3.42360", "EXCLSUM 19", 101130, 342360⟩,
  ⟨486, "1.01150", "3.56730", "EXCLSUM 19", 101150, 356730⟩,
  ⟨487, "1.01250", "4.63591", "EXCLSUM 19", 101250, 463591⟩,
  ⟨488, "1.01276", "4.85621", "EXCLSUM 19", 101276, 485621⟩,
  ⟨489, "1.01296", "5.34998", "EXCLSUM 19", 101296, 534998⟩,
  ⟨490, "1.01300", "5.47457", "EXCLSUM 19", 101300, 547457⟩,
  ⟨491, "1.01350", "6.04069", "EXCLSUM 19", 101350, 604069⟩,
  ⟨492, "1.01388", "6.79693", "EXCLSUM 19", 101388, 679693⟩,
  ⟨493, "1.01450", "8.20861", "EXCLSUM 19", 101450, 820861⟩,
  ⟨494, "1.01500", "9.34554", "EXCLSUM 19", 101500, 934554⟩,
  ⟨495, "1.01507", "9.53650", "EXCLSUM 19", 101507, 953650⟩,
  ⟨496, "1.01525", "10.24835", "EXCLSUM 19", 101525, 1024835⟩,
  ⟨497, "1.01543", "10.96326", "EXCLSUM 19", 101543, 1096326⟩,
  ⟨498, "1.01550", "11.18405", "EXCLSUM 19", 101550, 1118405⟩,
  ⟨499, "1.01558", "11.58435", "EXCLSUM 19", 101558, 1158435⟩,
  ⟨500, "1.01566", "11.98546", "EXCLSUM 19", 101566, 1198546⟩,
  ⟨501, "1.01570", "12.18598", "EXCLSUM 19", 101570, 1218598⟩,
  ⟨502, "1.01575", "12.43734", "EXCLSUM 19", 101575, 1243734⟩,
  ⟨503, "1.01599", "14.15410", "EXCLSUM 19", 101599, 1415410⟩,
  ⟨504, "1.01611", "14.57247", "EXCLSUM 19", 101611, 1457247⟩,
  ⟨505, "1.01620", "15.13341", "EXCLSUM 19", 101620, 1513341⟩,
  ⟨506, "1.01637", "16.13699", "EXCLSUM 19", 101637, 1613699⟩,
  ⟨507, "1.01650", "17.25093", "EXCLSUM 19", 101650, 1725093⟩,
  ⟨508, "1.01654", "17.66778", "EXCLSUM 19", 101654, 1766778⟩,
  ⟨509, "1.01668", "19.51184", "EXCLSUM 19", 101668, 1951184⟩,
  ⟨510, "1.01673", "19.89119", "EXCLSUM 19", 101673, 1989119⟩,
  ⟨511, "1.01678", "20.27049", "EXCLSUM 19", 101678, 2027049⟩,
  ⟨512, "1.01685", "20.78095", "EXCLSUM 19", 101685, 2078095⟩,
  ⟨513, "1.01694", "21.61538", "EXCLSUM 19", 101694, 2161538⟩,
  ⟨514, "1.01700", "22.06614", "EXCLSUM 19", 101700, 2206614⟩,
  ⟨515, "1.01709", "23.14639", "EXCLSUM 19", 101709, 2314639⟩,
  ⟨516, "1.01710", "23.25869", "EXCLSUM 19", 101710, 2325869⟩,
  ⟨517, "1.01716", "23.88835", "EXCLSUM 19", 101716, 2388835⟩,
  ⟨518, "1.01716", "23.98128", "EXCLSUM 19", 101716, 2398128⟩,
  ⟨519, "1.01720", "24.88813", "EXCLSUM 19", 101720, 2488813⟩,
  ⟨520, "1.01726", "26.24761", "EXCLSUM 19", 101726, 2624761⟩,
  ⟨521, "1.01750", "28.33008", "EXCLSUM 19", 101750, 2833008⟩,
  ⟨522, "1.01759", "29.47729", "EXCLSUM 19", 101759, 2947729⟩,
  ⟨523, "1.01766", "30.74380", "EXCLSUM 19", 101766, 3074380⟩,
  ⟨524, "1.01772", "31.82951", "EXCLSUM 19", 101772, 3182951⟩,
  ⟨525, "1.01782", "33.22513", "EXCLSUM 19", 101782, 3322513⟩,
  ⟨526, "1.01800", "35.77245", "EXCLSUM 19", 101800, 3577245⟩,
  ⟨527, "1.01810", "36.98828", "EXCLSUM 19", 101810, 3698828⟩,
  ⟨528, "1.01814", "37.47453", "EXCLSUM 19", 101814, 3747453⟩,
  ⟨529, "1.01815", "37.64742", "EXCLSUM 19", 101815, 3764742⟩,
  ⟨530, "1.01821", "38.68496", "EXCLSUM 19", 101821, 3868496⟩,
  ⟨531, "1.01828", "39.89091", "EXCLSUM 19", 101828, 3989091⟩,
  ⟨532, "1.01832", "40.69053", "EXCLSUM 19", 101832, 4069053⟩,
  ⟨533, "1.01848", "43.73537", "EXCLSUM 19", 101848, 4373537⟩,
  ⟨534, "1.01850", "44.12274", "EXCLSUM 19", 101850, 4412274⟩,
  ⟨535, "1.01862", "45.75508", "EXCLSUM 19", 101862, 4575508⟩,
  ⟨536, "1.01864", "45.83870", "EXCLSUM 19", 101864, 4583870⟩,
  ⟨537, "1.01868", "46.00612", "EXCLSUM 19", 101868, 4600612⟩,
  ⟨538, "1.01870", "46.08834", "EXCLSUM 19", 101870, 4608834⟩,
  ⟨539, "1.01878", "46.41527", "EXCLSUM 19", 101878, 4641527⟩,
  ⟨540, "1.01887", "47.14470", "EXCLSUM 19", 101887, 4714470⟩,
  ⟨541, "1.01896", "47.00013", "EXCLSUM 19", 101896, 4700013⟩,
  ⟨542, "1.01900", "47.19204", "EXCLSUM 19", 101900, 4719204⟩,
  ⟨543, "1.01910", "48.83609", "EXCLSUM 19", 101910, 4883609⟩,
  ⟨544, "1.01912", "49.13189", "EXCLSUM 19", 101912, 4913189⟩,
  ⟨545, "1.01914", "49.39189", "EXCLSUM 19", 101914, 4939189⟩,
  ⟨546, "1.01921", "49.38032", "EXCLSUM 19", 101921, 4938032⟩,
  ⟨547, "1.01925", "49.34589", "EXCLSUM 19", 101925, 4934589⟩,
  ⟨548, "1.01930", "49.28344", "EXCLSUM 19", 101930, 4928344⟩,
  ⟨549, "1.01942", "49.13330", "EXCLSUM 19", 101942, 4913330⟩,
  ⟨550, "1.01944", "49.20486", "EXCLSUM 19", 101944, 4920486⟩,
  ⟨551, "1.01945", "49.37341", "EXCLSUM 19", 101945, 4937341⟩,
  ⟨552, "1.01950", "50.21603", "EXCLSUM 19", 101950, 5021603⟩
]

def rFile_5 : List RLine := [
  ⟨553, "1.01951", "50.29290", "EXCLSUM 19", 101951, 5029290⟩,
  ⟨554, "1.01955", "49.67462", "EXCLSUM 19", 101955, 4967462⟩,
  ⟨555, "1.01962", "48.59289", "EXCLSUM 19", 101962, 4859289⟩,
  ⟨556, "1.01964", "48.28375", "EXCLSUM 19", 101964, 4828375⟩,
  ⟨557, "1.01965", "48.06972", "EXCLSUM 19", 101965, 4806972⟩,
  ⟨558, "1.01966", "47.85567", "EXCLSUM 19", 101966, 4785567⟩,
  ⟨559, "1.01968", "47.42730", "EXCLSUM 19", 101968, 4742730⟩,
  ⟨560, "1.01969", "47.39468", "EXCLSUM 19", 101969, 4739468⟩,
  ⟨561, "1.01975", "47.21256", "EXCLSUM 19", 101975, 4721256⟩,
  ⟨562, "1.01979", "47.09118", "EXCLSUM 19", 101979, 4709118⟩,
  ⟨563, "1.01985", "46.36033", "EXCLSUM 19", 101985, 4636033⟩,
  ⟨564, "1.01990", "45.72681", "EXCLSUM 19", 101990, 4572681⟩,
  ⟨565, "1.01995", "45.52858", "EXCLSUM 19", 101995, 4552858⟩,
  ⟨566, "1.02000", "45.32414", "EXCLSUM 19", 102000, 4532414⟩,
  ⟨567, "1.02005", "45.00913", "EXCLSUM 19", 102005, 4500913⟩,
  ⟨568, "1.02006", "44.94644", "EXCLSUM 19", 102006, 4494644⟩,
  ⟨569, "1.02013", "44.48161", "EXCLSUM 19", 102013, 4448161⟩,
  ⟨570, "1.02015", "44.14813", "EXCLSUM 19", 102015, 4414813⟩,
  ⟨571, "1.02043", "39.47974", "EXCLSUM 19", 102043, 3947974⟩,
  ⟨572, "1.02045", "39.40018", "EXCLSUM 19", 102045, 3940018⟩,
  ⟨573, "1.02050", "39.20156", "EXCLSUM 19", 102050, 3920156⟩,
  ⟨574, "1.02053", "39.04798", "EXCLSUM 19", 102053, 3904798⟩,
  ⟨575, "1.02058", "38.79202", "EXCLSUM 19", 102058, 3879202⟩,
  ⟨576, "1.02060", "38.69353", "EXCLSUM 19", 102060, 3869353⟩,
  ⟨577, "1.02065", "35.70305", "EXCLSUM 19", 102065, 3570305⟩,
  ⟨578, "1.02076", "33.55386", "EXCLSUM 19", 102076, 3355386⟩,
  ⟨579, "1.02086", "31.85972", "EXCLSUM 19", 102086, 3185972⟩,
  ⟨580, "1.02096", "32.96867", "EXCLSUM 19", 102096, 3296867⟩,
  ⟨581, "1.02100", "32.42265", "EXCLSUM 19", 102100, 3242265⟩,
  ⟨582, "1.02102", "32.03818", "EXCLSUM 19", 102102, 3203818⟩,
  ⟨583, "1.02122", "28.13579", "EXCLSUM 19", 102122, 2813579⟩,
  ⟨584, "1.02131", "26.87975", "EXCLSUM 19", 102131, 2687975⟩,
  ⟨585, "1.02141", "25.39206", "EXCLSUM 19", 102141, 2539206⟩,
  ⟨586, "1.02150", "24.59312", "EXCLSUM 19", 102150, 2459312⟩,
  ⟨587, "1.02151", "24.53442", "EXCLSUM 19", 102151, 2453442⟩,
  ⟨588, "1.02154", "24.36622", "EXCLSUM 19", 102154, 2436622⟩,
  ⟨589, "1.02168", "22.22037", "EXCLSUM 19", 102168, 2222037⟩,
  ⟨590, "1.02185", "21.25185", "EXCLSUM 19", 102185, 2125185⟩,
  ⟨591, "1.02190", "20.87203", "EXCLSUM 19", 102190, 2087203⟩,
  ⟨592, "1.02207", "19.57971", "EXCLSUM 19", 102207, 1957971⟩,
  ⟨593, "1.02208", "19.50153", "EXCLSUM 19", 102208, 1950153⟩,
  ⟨594, "1.02223", "17.75816", "EXCLSUM 19", 102223, 1775816⟩,
  ⟨595, "1.02230", "16.85045", "EXCLSUM 19", 102230, 1685045⟩,
  ⟨596, "1.02232", "16.59113", "EXCLSUM 19", 102232, 1659113⟩,
  ⟨597, "1.02250", "15.54325", "EXCLSUM 19", 102250, 1554325⟩,
  ⟨598, "1.02270", "14.69146", "EXCLSUM 19", 102270, 1469146⟩,
  ⟨599, "1.02274", "14.52143", "EXCLSUM 19", 102274, 1452143⟩,
  ⟨600, "1.02274", "14.50587", "EXCLSUM 19", 102274, 1450587⟩,
  ⟨601, "1.02282", "14.17311", "EXCLSUM 19", 102282, 1417311⟩,
  ⟨602, "1.02300", "13.38590", "EXCLSUM 19", 102300, 1338590⟩,
  ⟨603, "1.02325", "12.31827", "EXCLSUM 19", 102325, 1231827⟩,
  ⟨604, "1.02327", "12.22730", "EXCLSUM 19", 102327, 1222730⟩,
  ⟨605, "1.02350", "11.30355", "EXCLSUM 19", 102350, 1130355⟩,
  ⟨606, "1.02397", "10.05703", "EXCLSUM 19", 102397, 1005703⟩,
  ⟨607, "1.02450", "8.82508", "EXCLSUM 19", 102450, 882508⟩,
  ⟨608, "1.02500", "7.70305", "EXCLSUM 19", 102500, 770305⟩,
  ⟨609, "1.02532", "6.99301", "EXCLSUM 19", 102532, 699301⟩,
  ⟨610, "1.02535", "6.94125", "EXCLSUM 19", 102535, 694125⟩,
  ⟨611, "1.02550", "6.70673", "EXCLSUM 19", 102550, 670673⟩,
  ⟨612, "1.02650", "5.61215", "EXCLSUM 19", 102650, 561215⟩,
  ⟨613, "1.02750", "4.47690", "EXCLSUM 19", 102750, 447690⟩,
  ⟨614, "1.02752", "4.46055", "EXCLSUM 19", 102752, 446055⟩,
  ⟨615, "1.02770", "4.50960", "EXCLSUM 19", 102770, 450960⟩,
  ⟨616, "1.02774", "4.47229", "EXCLSUM 19", 102774, 447229⟩,
  ⟨617, "1.02780", "4.41632", "EXCLSUM 19", 102780, 441632⟩,
  ⟨618, "1.02781", "4.40746", "EXCLSUM 19", 102781, 440746⟩,
  ⟨619, "1.02796", "4.27837", "EXCLSUM 19", 102796, 427837⟩,
  ⟨620, "1.02800", "4.26381", "EXCLSUM 19", 102800, 426381⟩,
  ⟨621, "1.02823", "3.98721", "EXCLSUM 19", 102823, 398721⟩,
  ⟨622, "1.02841", "3.87198", "EXCLSUM 19", 102841, 387198⟩,
  ⟨623, "1.02850", "3.83147", "EXCLSUM 19", 102850, 383147⟩,
  ⟨624, "1.02909", "3.56917", "EXCLSUM 19", 102909, 356917⟩,
  ⟨625, "1.02920", "3.52333", "EXCLSUM 19", 102920, 352333⟩,
  ⟨626, "1.02950", "3.40580", "EXCLSUM 19", 102950, 340580⟩,
  ⟨627, "1.02995", "3.36224", "EXCLSUM 19", 102995, 336224⟩,
  ⟨628, "1.03000", "3.35737", "EXCLSUM 19", 103000, 335737⟩,
  ⟨629, "1.03050", "3.30881", "EXCLSUM 19", 103050, 330881⟩,
  ⟨630, "1.03150", "2.72664", "EXCLSUM 19", 103150, 272664⟩,
  ⟨631, "1.03250", "2.60369", "EXCLSUM 19", 103250, 260369⟩,
  ⟨632, "1.03350", "2.34981", "EXCLSUM 19", 103350, 234981⟩,
  ⟨633, "1.03358", "2.32893", "EXCLSUM 19", 103358, 232893⟩,
  ⟨634, "1.03370", "2.28462", "EXCLSUM 19", 103370, 228462⟩,
  ⟨635, "1.03372", "2.27732", "EXCLSUM 19", 103372, 227732⟩,
  ⟨636, "1.03384", "2.23349", "EXCLSUM 19", 103384, 223349⟩,
  ⟨637, "1.03391", "2.20584", "EXCLSUM 19", 103391, 220584⟩,
  ⟨638, "1.03400", "2.19186", "EXCLSUM 19", 103400, 219186⟩,
  ⟨639, "1.03450", "2.11549", "EXCLSUM 19", 103450, 211549⟩,
  ⟨640, "1.03500", "2.10816", "EXCLSUM 19", 103500, 210816⟩,
  ⟨641, "1.03550", "2.09586", "EXCLSUM 19", 103550, 209586⟩,
  ⟨642, "1.03600", "2.03975", "EXCLSUM 19", 103600, 203975⟩,
  ⟨643, "1.03650", "1.96010", "EXCLSUM 19", 103650, 196010⟩,
  ⟨644, "1.03750", "2.00838", "EXCLSUM 19", 103750, 200838⟩,
  ⟨645, "1.03850", "1.70239", "EXCLSUM 19", 103850, 170239⟩,
  ⟨646, "1.03916", "1.66787", "EXCLSUM 19", 103916, 166787⟩,
  ⟨647, "1.03950", "1.65000", "EXCLSUM 19", 103950, 165000⟩,
  ⟨648, "1.03959", "1.64254", "EXCLSUM 19", 103959, 164254⟩,
  ⟨649, "1.03960", "1.63851", "EXCLSUM 19", 103960, 163851⟩,
  ⟨650, "1.03962", "1.63047", "EXCLSUM 19", 103962, 163047⟩,
  ⟨651, "1.03964", "1.62243", "EXCLSUM 19", 103964, 162243⟩,
  ⟨652, "1.03980", "1.62506", "EXCLSUM 19", 103980, 162506⟩
]

def rFile_6 : List RLine := [
  ⟨653, "1.04000", "1.62830", "EXCLSUM 19", 104000, 162830⟩,
  ⟨654, "1.04003", "1.62877", "EXCLSUM 19", 104003, 162877⟩,
  ⟨655, "1.04250", "1.52876", "EXCLSUM 19", 104250, 152876⟩,
  ⟨656, "1.04400", "1.46647", "EXCLSUM 19", 104400, 146647⟩,
  ⟨657, "1.04500", "1.42505", "EXCLSUM 19", 104500, 142505⟩,
  ⟨658, "1.04750", "1.32092", "EXCLSUM 19", 104750, 132092⟩,
  ⟨659, "1.04960", "1.24761", "EXCLSUM 19", 104960, 124761⟩,
  ⟨660, "1.04970", "1.23889", "EXCLSUM 19", 104970, 123889⟩,
  ⟨661, "1.04971", "1.23802", "EXCLSUM 19", 104971, 123802⟩,
  ⟨662, "1.04981", "1.22931", "EXCLSUM 19", 104981, 122931⟩,
  ⟨663, "1.04986", "1.23671", "EXCLSUM 19", 104986, 123671⟩,
  ⟨664, "1.05000", "1.25089", "EXCLSUM 19", 105000, 125089⟩,
  ⟨665, "1.05086", "1.23972", "EXCLSUM 19", 105086, 123972⟩,
  ⟨666, "1.05250", "1.21944", "EXCLSUM 19", 105250, 121944⟩,
  ⟨667, "1.05500", "1.19052", "EXCLSUM 19", 105500, 119052⟩,
  ⟨668, "1.05750", "1.17455", "EXCLSUM 19", 105750, 117455⟩,
  ⟨669, "1.05800", "1.17863", "EXCLSUM 19", 105800, 117863⟩,
  ⟨670, "1.05900", "1.06958", "EXCLSUM 19", 105900, 106958⟩,
  ⟨671, "1.05952", "1.06189", "EXCLSUM 19", 105952, 106189⟩,
  ⟨672, "1.05958", "1.05980", "EXCLSUM 19", 105958, 105980⟩,
  ⟨673, "1.05966", "1.05701", "EXCLSUM 19", 105966, 105701⟩,
  ⟨674, "1.05995", "1.07170", "EXCLSUM 19", 105995, 107170⟩,
  ⟨675, "1.06000", "1.07190", "EXCLSUM 19", 106000, 107190⟩,
  ⟨676, "1.06100", "1.06036", "EXCLSUM 19", 106100, 106036⟩,
  ⟨677, "1.06250", "1.04924", "EXCLSUM 19", 106250, 104924⟩,
  ⟨678, "1.06500", "1.03640", "EXCLSUM 19", 106500, 103640⟩,
  ⟨679, "1.06750", "1.01508", "EXCLSUM 19", 106750, 101508⟩,
  ⟨680, "1.07000", "0.99037", "EXCLSUM 19", 107000, 99037⟩,
  ⟨681, "1.07250", "0.97944", "EXCLSUM 19", 107250, 97944⟩,
  ⟨682, "1.07500", "0.98828", "EXCLSUM 19", 107500, 98828⟩,
  ⟨683, "1.07750", "0.99457", "EXCLSUM 19", 107750, 99457⟩,
  ⟨684, "1.08000", "0.98193", "EXCLSUM 19", 108000, 98193⟩,
  ⟨685, "1.08250", "0.96476", "EXCLSUM 19", 108250, 96476⟩,
  ⟨686, "1.08300", "0.95920", "EXCLSUM 19", 108300, 95920⟩,
  ⟨687, "1.08500", "0.93666", "EXCLSUM 19", 108500, 93666⟩,
  ⟨688, "1.08750", "0.91882", "EXCLSUM 19", 108750, 91882⟩,
  ⟨689, "1.08800", "0.92118", "EXCLSUM 19", 108800, 92118⟩,
  ⟨690, "1.09000", "0.93094", "EXCLSUM 19", 109000, 93094⟩,
  ⟨691, "1.09250", "0.94418", "EXCLSUM 19", 109250, 94418⟩,
  ⟨692, "1.09500", "0.94571", "EXCLSUM 19", 109500, 94571⟩,
  ⟨693, "1.09750", "0.93342", "EXCLSUM 19", 109750, 93342⟩,
  ⟨694, "1.10000", "0.91898", "EXCLSUM 19", 110000, 91898⟩,
  ⟨695, "1.10300", "0.89903", "EXCLSUM 19", 110300, 89903⟩,
  ⟨696, "1.10500", "0.89012", "EXCLSUM 19", 110500, 89012⟩,
  ⟨697, "1.11000", "0.88640", "EXCLSUM 19", 111000, 88640⟩,
  ⟨698, "1.11250", "0.88313", "EXCLSUM 19", 111250, 88313⟩,
  ⟨699, "1.11500", "0.87914", "EXCLSUM 19", 111500, 87914⟩,
  ⟨700, "1.12000", "0.86535", "EXCLSUM 19", 112000, 86535⟩,
  ⟨701, "1.12300", "0.86301", "EXCLSUM 19", 112300, 86301⟩,
  ⟨702, "1.12500", "0.86079", "EXCLSUM 19", 112500, 86079⟩,
  ⟨703, "1.12700", "0.86143", "EXCLSUM 19", 112700, 86143⟩,
  ⟨704, "1.13000", "0.86241", "EXCLSUM 19", 113000, 86241⟩,
  ⟨705, "1.13500", "0.87373", "EXCLSUM 19", 113500, 87373⟩,
  ⟨706, "1.13750", "0.87925", "EXCLSUM 19", 113750, 87925⟩,
  ⟨707, "1.14000", "0.88320", "EXCLSUM 19", 114000, 88320⟩,
  ⟨708, "1.14200", "0.88461", "EXCLSUM 19", 114200, 88461⟩,
  ⟨709, "1.14500", "0.88649", "EXCLSUM 19", 114500, 88649⟩,
  ⟨710, "1.15000", "0.89085", "EXCLSUM 19", 115000, 89085⟩,
  ⟨711, "1.15500", "0.89817", "EXCLSUM 19", 115500, 89817⟩,
  ⟨712, "1.16000", "0.88878", "EXCLSUM 19", 116000, 88878⟩,
  ⟨713, "1.16250", "0.89163", "EXCLSUM 19", 116250, 89163⟩,
  ⟨714, "1.16300", "0.89180", "EXCLSUM 19", 116300, 89180⟩,
  ⟨715, "1.16500", "0.89019", "EXCLSUM 19", 116500, 89019⟩,
  ⟨716, "1.17000", "0.90062", "EXCLSUM 19", 117000, 90062⟩,
  ⟨717, "1.17500", "0.89843", "EXCLSUM 19", 117500, 89843⟩,
  ⟨718, "1.18000", "0.90032", "EXCLSUM 19", 118000, 90032⟩,
  ⟨719, "1.18300", "0.90592", "EXCLSUM 19", 118300, 90592⟩,
  ⟨720, "1.18500", "0.90842", "EXCLSUM 19", 118500, 90842⟩,
  ⟨721, "1.18750", "0.90599", "EXCLSUM 19", 118750, 90599⟩,
  ⟨722, "1.19000", "0.90692", "EXCLSUM 19", 119000, 90692⟩,
  ⟨723, "1.19500", "0.91402", "EXCLSUM 19", 119500, 91402⟩,
  ⟨724, "1.20000", "0.92671", "EXCLSUM 19", 120000, 92671⟩,
  ⟨725, "1.20100", "0.93581", "EXCLSUM 19", 120100, 93581⟩,
  ⟨726, "1.20200", "0.94492", "EXCLSUM 19", 120200, 94492⟩,
  ⟨727, "1.20400", "0.92964", "EXCLSUM 19", 120400, 92964⟩,
  ⟨728, "1.20500", "0.92316", "EXCLSUM 19", 120500, 92316⟩,
  ⟨729, "1.21000", "0.93409", "EXCLSUM 19", 121000, 93409⟩,
  ⟨730, "1.21250", "0.93919", "EXCLSUM 19", 121250, 93919⟩,
  ⟨731, "1.21500", "0.94564", "EXCLSUM 19", 121500, 94564⟩,
  ⟨732, "1.22400", "0.96420", "EXCLSUM 19", 122400, 96420⟩,
  ⟨733, "1.22500", "0.96626", "EXCLSUM 19", 122500, 96626⟩,
  ⟨734, "1.22600", "0.96965", "EXCLSUM 19", 122600, 96965⟩,
  ⟨735, "1.23000", "0.98142", "EXCLSUM 19", 123000, 98142⟩,
  ⟨736, "1.23500", "0.99987", "EXCLSUM 19", 123500, 99987⟩,
  ⟨737, "1.23750", "1.00751", "EXCLSUM 19", 123750, 100751⟩,
  ⟨738, "1.24000", "1.01675", "EXCLSUM 19", 124000, 101675⟩,
  ⟨739, "1.24500", "1.02903", "EXCLSUM 19", 124500, 102903⟩,
  ⟨740, "1.24600", "1.02923", "EXCLSUM 19", 124600, 102923⟩,
  ⟨741, "1.25000", "1.02120", "EXCLSUM 19", 125000, 102120⟩,
  ⟨742, "1.25100", "1.02271", "EXCLSUM 19", 125100, 102271⟩,
  ⟨743, "1.25500", "1.03021", "EXCLSUM 19", 125500, 103021⟩,
  ⟨744, "1.26000", "1.05618", "EXCLSUM 19", 126000, 105618⟩,
  ⟨745, "1.26250", "1.07413", "EXCLSUM 19", 126250, 107413⟩,
  ⟨746, "1.26500", "1.09007", "EXCLSUM 19", 126500, 109007⟩,
  ⟨747, "1.26900", "1.10264", "EXCLSUM 19", 126900, 110264⟩,
  ⟨748, "1.27000", "1.10577", "EXCLSUM 19", 127000, 110577⟩,
  ⟨749, "1.27500", "1.09977", "EXCLSUM 19", 127500, 109977⟩,
  ⟨750, "1.27700", "1.10087", "EXCLSUM 19", 127700, 110087⟩,
  ⟨751, "1.28000", "1.10551", "EXCLSUM 19", 128000, 110551⟩,
  ⟨752, "1.28500", "1.11471", "EXCLSUM 19", 128500, 111471⟩
]

def rFile_7 : List RLine := [
  ⟨753, "1.28600", "1.11624", "EXCLSUM 19", 128600, 111624⟩,
  ⟨754, "1.28750", "1.11848", "EXCLSUM 19", 128750, 111848⟩,
  ⟨755, "1.29000", "1.12948", "EXCLSUM 19", 129000, 112948⟩,
  ⟨756, "1.29500", "1.15354", "EXCLSUM 19", 129500, 115354⟩,
  ⟨757, "1.29600", "1.15929", "EXCLSUM 19", 129600, 115929⟩,
  ⟨758, "1.30000", "1.18211", "EXCLSUM 19", 130000, 118211⟩,
  ⟨759, "1.30500", "1.20410", "EXCLSUM 19", 130500, 120410⟩,
  ⟨760, "1.31000", "1.22591", "EXCLSUM 19", 131000, 122591⟩,
  ⟨761, "1.31250", "1.23579", "EXCLSUM 19", 131250, 123579⟩,
  ⟨762, "1.31500", "1.23920", "EXCLSUM 19", 131500, 123920⟩,
  ⟨763, "1.32000", "1.22903", "EXCLSUM 19", 132000, 122903⟩,
  ⟨764, "1.32500", "1.21297", "EXCLSUM 19", 132500, 121297⟩,
  ⟨765, "1.32600", "1.21714", "EXCLSUM 19", 132600, 121714⟩,
  ⟨766, "1.33000", "1.23329", "EXCLSUM 19", 133000, 123329⟩,
  ⟨767, "1.33500", "1.28569", "EXCLSUM 19", 133500, 128569⟩,
  ⟨768, "1.33750", "1.29743", "EXCLSUM 19", 133750, 129743⟩,
  ⟨769, "1.34000", "1.31125", "EXCLSUM 19", 134000, 131125⟩,
  ⟨770, "1.34500", "1.31423", "EXCLSUM 19", 134500, 131423⟩,
  ⟨771, "1.35000", "1.34056", "EXCLSUM 19", 135000, 134056⟩,
  ⟨772, "1.35400", "1.37438", "EXCLSUM 19", 135400, 137438⟩,
  ⟨773, "1.35500", "1.38198", "EXCLSUM 19", 135500, 138198⟩,
  ⟨774, "1.35700", "1.39430", "EXCLSUM 19", 135700, 139430⟩,
  ⟨775, "1.36000", "1.40931", "EXCLSUM 19", 136000, 140931⟩,
  ⟨776, "1.36250", "1.42006", "EXCLSUM 19", 136250, 142006⟩,
  ⟨777, "1.36400", "1.42461", "EXCLSUM 19", 136400, 142461⟩,
  ⟨778, "1.36500", "1.42851", "EXCLSUM 19", 136500, 142851⟩,
  ⟨779, "1.36800", "1.44830", "EXCLSUM 19", 136800, 144830⟩,
  ⟨780, "1.37000", "1.46195", "EXCLSUM 19", 137000, 146195⟩,
  ⟨781, "1.37500", "1.48668", "EXCLSUM 19", 137500, 148668⟩,
  ⟨782, "1.38000", "1.49465", "EXCLSUM 19", 138000, 149465⟩,
  ⟨783, "1.38500", "1.50816", "EXCLSUM 19", 138500, 150816⟩,
  ⟨784, "1.38750", "1.51959", "EXCLSUM 19", 138750, 151959⟩,
  ⟨785, "1.39000", "1.53258", "EXCLSUM 19", 139000, 153258⟩,
  ⟨786, "1.39400", "1.55352", "EXCLSUM 19", 139400, 155352⟩,
  ⟨787, "1.39500", "1.55910", "EXCLSUM 19", 139500, 155910⟩,
  ⟨788, "1.40000", "1.58810", "EXCLSUM 19", 140000, 158810⟩,
  ⟨789, "1.41000", "1.64855", "EXCLSUM 19", 141000, 164855⟩,
  ⟨790, "1.41250", "1.66573", "EXCLSUM 19", 141250, 166573⟩,
  ⟨791, "1.42000", "1.71178", "EXCLSUM 19", 142000, 171178⟩,
  ⟨792, "1.42300", "1.73172", "EXCLSUM 19", 142300, 173172⟩,
  ⟨793, "1.42500", "1.74950", "EXCLSUM 19", 142500, 174950⟩,
  ⟨794, "1.43000", "1.77817", "EXCLSUM 19", 143000, 177817⟩,
  ⟨795, "1.43500", "1.79577", "EXCLSUM 19", 143500, 179577⟩,
  ⟨796, "1.43750", "1.80615", "EXCLSUM 19", 143750, 180615⟩,
  ⟨797, "1.44000", "1.82824", "EXCLSUM 19", 144000, 182824⟩,
  ⟨798, "1.44300", "1.84023", "EXCLSUM 19", 144300, 184023⟩,
  ⟨799, "1.45000", "1.87040", "EXCLSUM 19", 145000, 187040⟩,
  ⟨800, "1.46250", "1.92909", "EXCLSUM 19", 146250, 192909⟩,
  ⟨801, "1.47000", "1.95703", "EXCLSUM 19", 147000, 195703⟩,
  ⟨802, "1.47100", "1.96249", "EXCLSUM 19", 147100, 196249⟩,
  ⟨803, "1.47500", "1.98359", "EXCLSUM 19", 147500, 198359⟩,
  ⟨804, "1.48000", "2.00976", "EXCLSUM 19", 148000, 200976⟩,
  ⟨805, "1.48750", "2.05347", "EXCLSUM 19", 148750, 205347⟩,
  ⟨806, "1.49000", "2.06536", "EXCLSUM 19", 149000, 206536⟩,
  ⟨807, "1.49400", "2.07730", "EXCLSUM 19", 149400, 207730⟩,
  ⟨808, "1.50000", "2.09644", "EXCLSUM 19", 150000, 209644⟩,
  ⟨809, "1.51000", "2.12328", "EXCLSUM 19", 151000, 212328⟩,
  ⟨810, "1.51250", "2.12741", "EXCLSUM 19", 151250, 212741⟩,
  ⟨811, "1.51500", "2.12989", "EXCLSUM 19", 151500, 212989⟩,
  ⟨812, "1.52000", "2.14115", "EXCLSUM 19", 152000, 214115⟩,
  ⟨813, "1.52200", "2.14638", "EXCLSUM 19", 152200, 214638⟩,
  ⟨814, "1.52500", "2.15129", "EXCLSUM 19", 152500, 215129⟩,
  ⟨815, "1.53000", "2.16187", "EXCLSUM 19", 153000, 216187⟩,
  ⟨816, "1.53750", "2.17062", "EXCLSUM 19", 153750, 217062⟩,
  ⟨817, "1.54000", "2.17497", "EXCLSUM 19", 154000, 217497⟩,
  ⟨818, "1.54300", "2.18025", "EXCLSUM 19", 154300, 218025⟩,
  ⟨819, "1.55000", "2.19381", "EXCLSUM 19", 155000, 219381⟩,
  ⟨820, "1.56000", "2.24249", "EXCLSUM 19", 156000, 224249⟩,
  ⟨821, "1.56250", "2.25498", "EXCLSUM 19", 156250, 225498⟩,
  ⟨822, "1.57000", "2.29220", "EXCLSUM 19", 157000, 229220⟩,
  ⟨823, "1.57200", "2.29541", "EXCLSUM 19", 157200, 229541⟩,
  ⟨824, "1.57500", "2.30532", "EXCLSUM 19", 157500, 230532⟩,
  ⟨825, "1.58000", "2.31589", "EXCLSUM 19", 158000, 231589⟩,
  ⟨826, "1.58750", "2.33510", "EXCLSUM 19", 158750, 233510⟩,
  ⟨827, "1.59000", "2.34234", "EXCLSUM 19", 159000, 234234⟩,
  ⟨828, "1.59400", "2.36201", "EXCLSUM 19", 159400, 236201⟩,
  ⟨829, "1.59500", "2.35551", "EXCLSUM 19", 159500, 235551⟩,
  ⟨830, "1.60000", "2.38024", "EXCLSUM 19", 160000, 238024⟩,
  ⟨831, "1.61000", "2.43074", "EXCLSUM 19", 161000, 243074⟩,
  ⟨832, "1.61250", "2.44323", "EXCLSUM 19", 161250, 244323⟩,
  ⟨833, "1.62000", "2.45735", "EXCLSUM 19", 162000, 245735⟩,
  ⟨834, "1.62300", "2.46184", "EXCLSUM 19", 162300, 246184⟩,
  ⟨835, "1.62500", "2.46918", "EXCLSUM 19", 162500, 246918⟩,
  ⟨836, "1.63000", "2.49018", "EXCLSUM 19", 163000, 249018⟩,
  ⟨837, "1.63300", "2.50101", "EXCLSUM 19", 163300, 250101⟩,
  ⟨838, "1.63750", "2.51710", "EXCLSUM 19", 163750, 251710⟩,
  ⟨839, "1.64000", "2.52991", "EXCLSUM 19", 164000, 252991⟩,
  ⟨840, "1.64300", "2.54505", "EXCLSUM 19", 164300, 254505⟩,
  ⟨841, "1.65000", "2.56011", "EXCLSUM 19", 165000, 256011⟩,
  ⟨842, "1.66000", "2.56836", "EXCLSUM 19", 166000, 256836⟩,
  ⟨843, "1.66250", "2.57024", "EXCLSUM 19", 166250, 257024⟩,
  ⟨844, "1.66900", "2.56490", "EXCLSUM 19", 166900, 256490⟩,
  ⟨845, "1.67000", "2.56298", "EXCLSUM 19", 167000, 256298⟩,
  ⟨846, "1.67400", "2.54713", "EXCLSUM 19", 167400, 254713⟩,
  ⟨847, "1.67500", "2.54570", "EXCLSUM 19", 167500, 254570⟩,
  ⟨848, "1.68000", "2.53575", "EXCLSUM 19", 168000, 253575⟩,
  ⟨849, "1.68750", "2.50651", "EXCLSUM 19", 168750, 250651⟩,
  ⟨850, "1.69000", "2.50061", "EXCLSUM 19", 169000, 250061⟩,
  ⟨851, "1.69300", "2.49694", "EXCLSUM 19", 169300, 249694⟩,
  ⟨852, "1.70000", "2.45453", "EXCLSUM 19", 170000, 245453⟩
]

def rFile_8 : List RLine := [
  ⟨853, "1.71000", "2.41291", "EXCLSUM 19", 171000, 241291⟩,
  ⟨854, "1.71250", "2.40624", "EXCLSUM 19", 171250, 240624⟩,
  ⟨855, "1.71600", "2.39055", "EXCLSUM 19", 171600, 239055⟩,
  ⟨856, "1.72000", "2.40085", "EXCLSUM 19", 172000, 240085⟩,
  ⟨857, "1.72300", "2.41006", "EXCLSUM 19", 172300, 241006⟩,
  ⟨858, "1.72500", "2.40360", "EXCLSUM 19", 172500, 240360⟩,
  ⟨859, "1.73000", "2.38628", "EXCLSUM 19", 173000, 238628⟩,
  ⟨860, "1.73750", "2.33575", "EXCLSUM 19", 173750, 233575⟩,
  ⟨861, "1.74000", "2.32399", "EXCLSUM 19", 174000, 232399⟩,
  ⟨862, "1.74200", "2.31662", "EXCLSUM 19", 174200, 231662⟩,
  ⟨863, "1.75000", "2.29808", "EXCLSUM 19", 175000, 229808⟩,
  ⟨864, "1.75800", "2.28687", "EXCLSUM 19", 175800, 228687⟩,
  ⟨865, "1.76000", "2.28551", "EXCLSUM 19", 176000, 228551⟩,
  ⟨866, "1.76250", "2.28308", "EXCLSUM 19", 176250, 228308⟩,
  ⟨867, "1.77000", "2.26419", "EXCLSUM 19", 177000, 226419⟩,
  ⟨868, "1.77400", "2.25317", "EXCLSUM 19", 177400, 225317⟩,
  ⟨869, "1.77500", "2.25061", "EXCLSUM 19", 177500, 225061⟩,
  ⟨870, "1.78000", "2.24035", "EXCLSUM 19", 178000, 224035⟩,
  ⟨871, "1.78750", "2.21986", "EXCLSUM 19", 178750, 221986⟩,
  ⟨872, "1.79000", "2.21694", "EXCLSUM 19", 179000, 221694⟩,
  ⟨873, "1.79300", "2.21428", "EXCLSUM 19", 179300, 221428⟩,
  ⟨874, "1.79800", "2.19654", "EXCLSUM 19", 179800, 219654⟩,
  ⟨875, "1.80000", "2.19352", "EXCLSUM 19", 180000, 219352⟩,
  ⟨876, "1.81000", "2.17669", "EXCLSUM 19", 181000, 217669⟩,
  ⟨877, "1.81250", "2.17245", "EXCLSUM 19", 181250, 217245⟩,
  ⟨878, "1.82000", "2.15343", "EXCLSUM 19", 182000, 215343⟩,
  ⟨879, "1.82500", "2.13756", "EXCLSUM 19", 182500, 213756⟩,
  ⟨880, "1.82600", "2.13420", "EXCLSUM 19", 182600, 213420⟩,
  ⟨881, "1.83000", "2.12864", "EXCLSUM 19", 183000, 212864⟩,
  ⟨882, "1.83750", "2.12606", "EXCLSUM 19", 183750, 212606⟩,
  ⟨883, "1.84000", "2.11843", "EXCLSUM 19", 184000, 211843⟩,
  ⟨884, "1.84100", "2.22600", "ANASHIN 18A", 184100, 222600⟩,
  ⟨885, "1.84900", "2.06677", "EXCLSUM 19", 184900, 206677⟩,
  ⟨886, "1.85000", "2.06290", "EXCLSUM 19", 185000, 206290⟩,
  ⟨887, "1.86000", "2.02198", "EXCLSUM 19", 186000, 202198⟩,
  ⟨888, "1.86250", "2.01146", "EXCLSUM 19", 186250, 201146⟩,
  ⟨889, "1.87000", "1.99885", "EXCLSUM 19", 187000, 199885⟩,
  ⟨890, "1.87100", "1.99919", "EXCLSUM 19", 187100, 199919⟩,
  ⟨891, "1.87400", "2.01401", "EXCLSUM 19", 187400, 201401⟩,
  ⟨892, "1.87500", "2.01363", "EXCLSUM 19", 187500, 201363⟩,
  ⟨893, "1.87700", "2.01386", "EXCLSUM 19", 187700, 201386⟩,
  ⟨894, "1.88000", "2.01467", "EXCLSUM 19", 188000, 201467⟩,
  ⟨895, "1.88750", "2.01824", "EXCLSUM 19", 188750, 201824⟩,
  ⟨896, "1.88900", "2.04875", "EXCLSUM 19", 188900, 204875⟩,
  ⟨897, "1.89000", "2.07496", "EXCLSUM 19", 189000, 207496⟩,
  ⟨898, "1.89300", "2.06603", "EXCLSUM 19", 189300, 206603⟩,
  ⟨899, "1.90000", "2.04352", "EXCLSUM 19", 190000, 204352⟩,
  ⟨900, "1.90100", "2.03956", "EXCLSUM 19", 190100, 203956⟩,
  ⟨901, "1.90300", "2.03977", "EXCLSUM 19", 190300, 203977⟩,
  ⟨902, "1.90750", "2.01529", "EXCLSUM 19", 190750, 201529⟩,
  ⟨903, "1.91000", "2.00125", "EXCLSUM 19", 191000, 200125⟩,
  ⟨904, "1.91250", "1.99767", "EXCLSUM 19", 191250, 199767⟩,
  ⟨905, "1.91300", "1.99986", "EXCLSUM 19", 191300, 199986⟩,
  ⟨906, "1.92000", "2.03141", "EXCLSUM 19", 192000, 203141⟩,
  ⟨907, "1.92500", "2.05997", "EXCLSUM 19", 192500, 205997⟩,
  ⟨908, "1.92600", "2.06564", "EXCLSUM 19", 192600, 206564⟩,
  ⟨909, "1.92700", "2.08043", "EXCLSUM 19", 192700, 208043⟩,
  ⟨910, "1.93000", "2.09977", "EXCLSUM 19", 193000, 209977⟩,
  ⟨911, "1.93700", "2.14100", "ANASHIN 18A", 193700, 214100⟩,
  ⟨912, "1.93750", "2.13061", "EXCLSUM 19", 193750, 213061⟩,
  ⟨913, "1.93800", "2.12958", "EXCLSUM 19", 193800, 212958⟩,
  ⟨914, "1.94000", "2.12483", "EXCLSUM 19", 194000, 212483⟩,
  ⟨915, "1.94500", "2.12486", "EXCLSUM 19", 194500, 212486⟩,
  ⟨916, "1.95000", "2.11716", "EXCLSUM 19", 195000, 211716⟩,
  ⟨917, "1.95100", "2.11451", "EXCLSUM 19", 195100, 211451⟩,
  ⟨918, "1.95300", "2.10948", "EXCLSUM 19", 195300, 210948⟩,
  ⟨919, "1.96000", "2.10646", "EXCLSUM 19", 196000, 210646⟩,
  ⟨920, "1.96200", "2.10092", "EXCLSUM 19", 196200, 210092⟩,
  ⟨921, "1.96250", "2.10061", "EXCLSUM 19", 196250, 210061⟩,
  ⟨922, "1.96700", "2.11572", "EXCLSUM 19", 196700, 211572⟩,
  ⟨923, "1.97000", "2.12372", "EXCLSUM 19", 197000, 212372⟩,
  ⟨924, "1.97500", "2.12641", "EXCLSUM 19", 197500, 212641⟩,
  ⟨925, "1.97800", "2.13718", "EXCLSUM 19", 197800, 213718⟩,
  ⟨926, "1.98000", "2.14564", "EXCLSUM 19", 198000, 214564⟩,
  ⟨927, "1.98750", "2.15890", "EXCLSUM 19", 198750, 215890⟩,
  ⟨928, "1.98800", "2.16236", "EXCLSUM 19", 198800, 216236⟩,
  ⟨929, "1.98900", "2.16963", "EXCLSUM 19", 198900, 216963⟩,
  ⟨930, "1.99000", "2.17542", "EXCLSUM 19", 199000, 217542⟩,
  ⟨931, "2.00000", "2.18000", "BAI 01", 200000, 218000⟩,
  ⟨932, "2.03730", "2.23800", "ANASHIN 18A", 203730, 223800⟩,
  ⟨933, "2.13570", "2.27500", "ANASHIN 18A", 213570, 227500⟩,
  ⟨934, "2.20000", "2.38000", "BAI 01", 220000, 238000⟩,
  ⟨935, "2.23920", "2.20800", "ANASHIN 18A", 223920, 220800⟩,
  ⟨936, "2.33950", "2.19400", "ANASHIN 18A", 233950, 219400⟩,
  ⟨937, "2.40000", "2.38000", "BAI 01", 240000, 238000⟩,
  ⟨938, "2.44410", "2.17500", "ANASHIN 18A", 244410, 217500⟩,
  ⟨939, "2.50000", "2.39000", "BAI 01", 250000, 239000⟩,
  ⟨940, "2.54260", "2.22200", "ANASHIN 18A", 254260, 222200⟩,
  ⟨941, "2.60000", "2.38000", "BAI 01", 260000, 238000⟩,
  ⟨942, "2.60000", "2.64000", "BAI 00C", 260000, 264000⟩,
  ⟨943, "+5.10", "selection", "Hadronic selection", 0, 0⟩,
  ⟨944, "+0.06", "factor", "f factor", 0, 0⟩,
  ⟨945, "+0.00", "background", "TAU-pair background", 0, 0⟩,
  ⟨946, "+0.04", "from", "Background from Bhabha events", 0, 0⟩,
  ⟨947, "+4.10", "efficiency", "Hadronic efficiency determination", 0, 0⟩,
  ⟨948, "+0.50", "efficiency", "Trigger efficiency", 0, 0⟩,
  ⟨949, "+2.60", "corrections", "Radiative corrections", 0, 0⟩,
  ⟨950, "2.64480", "2.22000", "ANASHIN 18A", 264480, 222000⟩,
  ⟨951, "2.70000", "2.30000", "BAI 01", 270000, 230000⟩,
  ⟨952, "2.74460", "2.26900", "ANASHIN 18A", 274460, 226900⟩
]

def rFile_9 : List RLine := [
  ⟨953, "2.80000", "2.17000", "BAI 01", 280000, 217000⟩,
  ⟨954, "2.84970", "2.22300", "ANASHIN 18A", 284970, 222300⟩,
  ⟨955, "2.90000", "2.22000", "BAI 01", 290000, 222000⟩,
  ⟨956, "2.94890", "2.23400", "ANASHIN 18A", 294890, 223400⟩,
  ⟨957, "3.00000", "2.21000", "BAI 01", 300000, 221000⟩,
  ⟨958, "3.04810", "2.27800", "ANASHIN 18A", 304810, 227800⟩,
  ⟨959, "3.07670", "2.18800", "ANASHIN 18A", 307670, 218800⟩,
  ⟨960, "3.11960", "2.23500", "ANASHIN 18A", 311960, 223500⟩,
  ⟨961, "3.20000", "2.21000", "BAI 00C", 320000, 221000⟩,
  ⟨962, "+3.80", "selection", "Hadronic selection", 0, 0⟩,
  ⟨963, "+0.15", "factor", "f factor", 0, 0⟩,
  ⟨964, "+0.00", "background", "TAU-pair background", 0, 0⟩,
  ⟨965, "+0.04", "from", "Background from Bhabha events", 0, 0⟩,
  ⟨966, "+1.90", "efficiency", "Hadronic efficiency determination", 0, 0⟩,
  ⟨967, "+0.50", "efficiency", "Trigger efficiency", 0, 0⟩,
  ⟨968, "+2.20", "corrections", "Radiative corrections", 0, 0⟩,
  ⟨969, "3.22250", "2.19500", "ANASHIN 18A", 322250, 219500⟩,
  ⟨970, "3.31470", "2.21900", "ANASHIN 18A", 331470, 221900⟩,
  ⟨971, "3.40000", "2.38000", "BAI 00C", 340000, 238000⟩,
  ⟨972, "+4.60", "selection", "Hadronic selection", 0, 0⟩,
  ⟨973, "+0.27", "factor", "f factor", 0, 0⟩,
  ⟨974, "+0.00", "background", "TAU-pair background", 0, 0⟩,
  ⟨975, "+0.04", "from", "Background from Bhabha events", 0, 0⟩,
  ⟨976, "+2.90", "efficiency", "Hadronic efficiency determination", 0, 0⟩,
  ⟨977, "+0.50", "efficiency", "Trigger efficiency", 0, 0⟩,
  ⟨978, "+3.00", "corrections", "Radiative corrections", 0, 0⟩,
  ⟨979, "3.41830", "2.18500", "ANASHIN 18A", 341830, 218500⟩,
  ⟨980, "3.49960", "2.22400", "ANASHIN 18A", 349960, 222400⟩,
  ⟨981, "3.52080", "2.20100", "ANASHIN 18A", 352080, 220100⟩,
  ⟨982, "3.55000", "2.23000", "BAI 00C", 355000, 223000⟩,
  ⟨983, "+5.50", "selection", "Hadronic selection", 0, 0⟩,
  ⟨984, "+0.27", "factor", "f factor", 0, 0⟩,
  ⟨985, "+0.00", "background", "TAU-pair background", 0, 0⟩,
  ⟨986, "+0.04", "from", "Background from Bhabha events", 0, 0⟩,
  ⟨987, "+2.30", "efficiency", "Hadronic efficiency determination", 0, 0⟩,
  ⟨988, "+0.50", "efficiency", "Trigger efficiency", 0, 0⟩,
  ⟨989, "+2.40", "corrections", "Radiative corrections", 0, 0⟩,
  ⟨990, "3.59800", "2.46000", "RAPIDIS 77", 359800, 246000⟩,
  ⟨991, "3.61820", "2.21800", "ANASHIN 18A", 361820, 221800⟩,
  ⟨992, "3.67000", "2.50000", "OSTERHELD 86", 367000, 250000⟩,
  ⟨993, "3.67000", "2.18000", "SCHINDLER 79", 367000, 218000⟩,
  ⟨994, "3.69200", "2.40000", "RAPIDIS 77", 369200, 240000⟩,
  ⟨995, "3.69200", "2.06000", "SCHINDLER 79", 369200, 206000⟩,
  ⟨996, "3.70000", "2.23000", "BAI 01", 370000, 223000⟩,
  ⟨997, "3.70400", "2.28000", "SCHINDLER 79", 370400, 228000⟩,
  ⟨998, "3.71000", "2.35000", "RAPIDIS 77", 371000, 235000⟩,
  ⟨999, "3.71600", "2.08000", "SCHINDLER 79", 371600, 208000⟩,
  ⟨1000, "3.71940", "2.22800", "ANASHIN 18A", 371940, 222800⟩,
  ⟨1001, "3.72800", "2.67000", "SCHINDLER 79", 372800, 267000⟩,
  ⟨1002, "3.73000", "2.10000", "BAI 01", 373000, 210000⟩,
  ⟨1003, "3.73000", "2.48000", "RAPIDIS 77", 373000, 248000⟩,
  ⟨1004, "3.74000", "2.94000", "RAPIDIS 77", 374000, 294000⟩,
  ⟨1005, "3.74000", "2.66000", "SCHINDLER 79", 374000, 266000⟩,
  ⟨1006, "3.74600", "2.60000", "SCHINDLER 79", 374600, 260000⟩,
  ⟨1007, "3.75000", "2.47000", "BAI 01", 375000, 247000⟩,
  ⟨1008, "3.75000", "3.34000", "RAPIDIS 77", 375000, 334000⟩,
  ⟨1009, "3.75200", "3.49000", "SCHINDLER 79", 375200, 349000⟩,
  ⟨1010, "3.75800", "3.76000", "SCHINDLER 79", 375800, 376000⟩,
  ⟨1011, "3.76000", "2.77000", "BAI 01", 376000, 277000⟩,
  ⟨1012, "3.76200", "3.92000", "RAPIDIS 77", 376200, 392000⟩,
  ⟨1013, "3.76400", "3.29000", "BAI 01", 376400, 329000⟩,
  ⟨1014, "3.76400", "4.04000", "SCHINDLER 79", 376400, 404000⟩,
  ⟨1015, "3.76600", "4.40000", "RAPIDIS 77", 376600, 440000⟩,
  ⟨1016, "3.76800", "3.80000", "BAI 01", 376800, 380000⟩,
  ⟨1017, "3.77000", "3.55000", "BAI 01", 377000, 355000⟩,
  ⟨1018, "3.77000", "4.34000", "RAPIDIS 77", 377000, 434000⟩,
  ⟨1019, "3.77000", "4.13000", "SCHINDLER 79", 377000, 413000⟩,
  ⟨1020, "3.77100", "3.47000", "SCHINDLER 79", 377100, 347000⟩,
  ⟨1021, "3.77200", "3.12000", "BAI 01", 377200, 312000⟩,
  ⟨1022, "3.77200", "3.81000", "SCHINDLER 79", 377200, 381000⟩,
  ⟨1023, "3.77400", "4.59000", "RAPIDIS 77", 377400, 459000⟩,
  ⟨1024, "3.77600", "3.26000", "BAI 01", 377600, 326000⟩,
  ⟨1025, "3.77600", "3.32000", "SCHINDLER 79", 377600, 332000⟩,
  ⟨1026, "3.78000", "3.28000", "BAI 01", 378000, 328000⟩,
  ⟨1027, "3.78000", "4.23000", "RAPIDIS 77", 378000, 423000⟩,
  ⟨1028, "3.78200", "2.64000", "SCHINDLER 79", 378200, 264000⟩,
  ⟨1029, "3.78600", "3.40000", "RAPIDIS 77", 378600, 340000⟩,
  ⟨1030, "3.78800", "2.46000", "SCHINDLER 79", 378800, 246000⟩,
  ⟨1031, "3.79000", "2.62000", "BAI 01", 379000, 262000⟩,
  ⟨1032, "3.79000", "3.27000", "RAPIDIS 77", 379000, 327000⟩,
  ⟨1033, "3.79400", "2.39000", "SCHINDLER 79", 379400, 239000⟩,
  ⟨1034, "3.80000", "3.12000", "RAPIDIS 77", 380000, 312000⟩,
  ⟨1035, "3.80000", "2.64000", "SCHINDLER 79", 380000, 264000⟩,
  ⟨1036, "3.81000", "2.38000", "BAI 01", 381000, 238000⟩,
  ⟨1037, "3.81000", "2.85000", "RAPIDIS 77", 381000, 285000⟩,
  ⟨1038, "3.81200", "2.13000", "SCHINDLER 79", 381200, 213000⟩,
  ⟨1039, "3.82100", "2.77000", "RAPIDIS 77", 382100, 277000⟩,
  ⟨1040, "3.82400", "2.49000", "SCHINDLER 79", 382400, 249000⟩,
  ⟨1041, "3.83000", "2.68000", "RAPIDIS 77", 383000, 268000⟩,
  ⟨1042, "3.83600", "2.20000", "SCHINDLER 79", 383600, 220000⟩,
  ⟨1043, "3.84800", "2.31000", "SCHINDLER 79", 384800, 231000⟩,
  ⟨1044, "3.85000", "2.47000", "BAI 01", 385000, 247000⟩,
  ⟨1045, "3.85000", "2.72000", "RAPIDIS 77", 385000, 272000⟩,
  ⟨1046, "3.86000", "2.32000", "SCHINDLER 79", 386000, 232000⟩,
  ⟨1047, "3.86500", "3.21000", "RAPIDIS 77", 386500, 321000⟩,
  ⟨1048, "3.87000", "2.93000", "RAPIDIS 77", 387000, 293000⟩,
  ⟨1049, "3.87200", "2.42000", "SCHINDLER 79", 387200, 242000⟩,
  ⟨1050, "3.87800", "2.49000", "OSTERHELD 86", 387800, 249000⟩,
  ⟨1051, "3.88400", "2.65000", "OSTERHELD 86", 388400, 265000⟩,
  ⟨1052, "3.88600", "3.39000", "RAPIDIS 77", 388600, 339000⟩
]

def rFile_10 : List RLine := [
  ⟨1053, "3.89000", "2.55000", "OSTERHELD 86", 389000, 255000⟩,
  ⟨1054, "3.89000", "2.64000", "BAI 01", 389000, 264000⟩,
  ⟨1055, "3.89600", "2.58000", "OSTERHELD 86", 389600, 258000⟩,
  ⟨1056, "3.90200", "2.78000", "OSTERHELD 86", 390200, 278000⟩,
  ⟨1057, "3.90800", "2.61000", "OSTERHELD 86", 390800, 261000⟩,
  ⟨1058, "3.91400", "3.23000", "OSTERHELD 86", 391400, 323000⟩,
  ⟨1059, "3.92000", "2.92000", "OSTERHELD 86", 392000, 292000⟩,
  ⟨1060, "3.92600", "2.71000", "OSTERHELD 86", 392600, 271000⟩,
  ⟨1061, "3.93000", "3.18000", "BAI 01", 393000, 318000⟩,
  ⟨1062, "3.93200", "3.07000", "OSTERHELD 86", 393200, 307000⟩,
  ⟨1063, "3.93800", "2.63000", "OSTERHELD 86", 393800, 263000⟩,
  ⟨1064, "3.94000", "2.94000", "BAI 01", 394000, 294000⟩,
  ⟨1065, "3.94400", "3.35000", "OSTERHELD 86", 394400, 335000⟩,
  ⟨1066, "3.95000", "2.97000", "BAI 01", 395000, 297000⟩,
  ⟨1067, "3.95000", "3.11000", "OSTERHELD 86", 395000, 311000⟩,
  ⟨1068, "3.95600", "2.80000", "OSTERHELD 86", 395600, 280000⟩,
  ⟨1069, "3.96000", "2.79000", "BAI 01", 396000, 279000⟩,
  ⟨1070, "3.96200", "2.97000", "OSTERHELD 86", 396200, 297000⟩,
  ⟨1071, "3.96800", "3.15000", "OSTERHELD 86", 396800, 315000⟩,
  ⟨1072, "3.97000", "3.29000", "BAI 01", 397000, 329000⟩,
  ⟨1073, "3.97400", "3.40000", "OSTERHELD 86", 397400, 340000⟩,
  ⟨1074, "3.98000", "3.13000", "BAI 01", 398000, 313000⟩,
  ⟨1075, "3.98000", "3.45000", "OSTERHELD 86", 398000, 345000⟩,
  ⟨1076, "3.98600", "3.75000", "OSTERHELD 86", 398600, 375000⟩,
  ⟨1077, "3.99000", "3.06000", "BAI 01", 399000, 306000⟩,
  ⟨1078, "3.99200", "3.43000", "OSTERHELD 86", 399200, 343000⟩,
  ⟨1079, "3.99800", "3.42000", "OSTERHELD 86", 399800, 342000⟩,
  ⟨1080, "4.00000", "3.16000", "BAI 01", 400000, 316000⟩,
  ⟨1081, "4.00400", "3.38000", "OSTERHELD 86", 400400, 338000⟩,
  ⟨1082, "4.01000", "3.53000", "BAI 01", 401000, 353000⟩,
  ⟨1083, "4.01000", "3.95000", "OSTERHELD 86", 401000, 395000⟩,
  ⟨1084, "4.01600", "3.84000", "OSTERHELD 86", 401600, 384000⟩,
  ⟨1085, "4.02000", "4.43000", "BAI 01", 402000, 443000⟩,
  ⟨1086, "4.02200", "4.72000", "OSTERHELD 86", 402200, 472000⟩,
  ⟨1087, "4.02700", "4.58000", "BAI 01", 402700, 458000⟩,
  ⟨1088, "4.02800", "4.68000", "OSTERHELD 86", 402800, 468000⟩,
  ⟨1089, "4.03000", "4.58000", "BAI 01", 403000, 458000⟩,
  ⟨1090, "4.03300", "4.32000", "BAI 01", 403300, 432000⟩,
  ⟨1091, "4.03400", "4.82000", "OSTERHELD 86", 403400, 482000⟩,
  ⟨1092, "4.04000", "4.40000", "BAI 01", 404000, 440000⟩,
  ⟨1093, "4.04000", "4.54000", "OSTERHELD 86", 404000, 454000⟩,
  ⟨1094, "4.04600", "4.61000", "OSTERHELD 86", 404600, 461000⟩,
  ⟨1095, "4.05000", "4.23000", "BAI 01", 405000, 423000⟩,
  ⟨1096, "4.05200", "4.43000", "OSTERHELD 86", 405200, 443000⟩,
  ⟨1097, "4.05800", "4.29000", "OSTERHELD 86", 405800, 429000⟩,
  ⟨1098, "4.06000", "4.65000", "BAI 01", 406000, 465000⟩,
  ⟨1099, "4.06400", "4.01000", "OSTERHELD 86", 406400, 401000⟩,
  ⟨1100, "4.07000", "4.04000", "OSTERHELD 86", 407000, 404000⟩,
  ⟨1101, "4.07000", "4.14000", "BAI 01", 407000, 414000⟩,
  ⟨1102, "4.07600", "4.06000", "OSTERHELD 86", 407600, 406000⟩,
  ⟨1103, "4.08000", "4.24000", "BAI 01", 408000, 424000⟩,
  ⟨1104, "4.08200", "3.92000", "OSTERHELD 86", 408200, 392000⟩,
  ⟨1105, "4.08800", "4.07000", "OSTERHELD 86", 408800, 407000⟩,
  ⟨1106, "4.09000", "4.06000", "BAI 01", 409000, 406000⟩,
  ⟨1107, "4.09400", "4.03000", "OSTERHELD 86", 409400, 403000⟩,
  ⟨1108, "4.10000", "3.97000", "BAI 01", 410000, 397000⟩,
  ⟨1109, "4.10000", "4.14000", "OSTERHELD 86", 410000, 414000⟩,
  ⟨1110, "4.10500", "4.03000", "OSTERHELD 86", 410500, 403000⟩,
  ⟨1111, "4.10900", "4.06000", "OSTERHELD 86", 410900, 406000⟩,
  ⟨1112, "4.11000", "3.92000", "BAI 01", 411000, 392000⟩,
  ⟨1113, "4.11300", "4.19000", "OSTERHELD 86", 411300, 419000⟩,
  ⟨1114, "4.11800", "4.06000", "OSTERHELD 86", 411800, 406000⟩,
  ⟨1115, "4.12000", "4.11000", "BAI 01", 412000, 411000⟩,
  ⟨1116, "4.12100", "4.20000", "OSTERHELD 86", 412100, 420000⟩,
  ⟨1117, "4.12500", "4.21000", "OSTERHELD 86", 412500, 421000⟩,
  ⟨1118, "4.12900", "4.14000", "OSTERHELD 86", 412900, 414000⟩,
  ⟨1119, "4.13000", "3.99000", "BAI 01", 413000, 399000⟩,
  ⟨1120, "4.13300", "4.08000", "OSTERHELD 86", 413300, 408000⟩,
  ⟨1121, "4.13600", "4.02000", "OSTERHELD 86", 413600, 402000⟩,
  ⟨1122, "4.14000", "3.83000", "BAI 01", 414000, 383000⟩,
  ⟨1123, "4.14100", "4.09000", "OSTERHELD 86", 414100, 409000⟩,
  ⟨1124, "4.14700", "4.24000", "OSTERHELD 86", 414700, 424000⟩,
  ⟨1125, "4.15000", "4.21000", "BAI 01", 415000, 421000⟩,
  ⟨1126, "4.15300", "4.28000", "OSTERHELD 86", 415300, 428000⟩,
  ⟨1127, "4.15900", "4.11000", "OSTERHELD 86", 415900, 411000⟩,
  ⟨1128, "4.16000", "4.12000", "BAI 01", 416000, 412000⟩,
  ⟨1129, "4.16500", "4.00000", "OSTERHELD 86", 416500, 400000⟩,
  ⟨1130, "4.17000", "4.12000", "BAI 01", 417000, 412000⟩,
  ⟨1131, "4.17100", "4.14000", "OSTERHELD 86", 417100, 414000⟩,
  ⟨1132, "4.17700", "4.06000", "OSTERHELD 86", 417700, 406000⟩,
  ⟨1133, "4.18000", "4.18000", "BAI 01", 418000, 418000⟩,
  ⟨1134, "4.18200", "4.38000", "OSTERHELD 86", 418200, 438000⟩,
  ⟨1135, "4.18500", "4.14000", "OSTERHELD 86", 418500, 414000⟩,
  ⟨1136, "4.19000", "3.87000", "OSTERHELD 86", 419000, 387000⟩,
  ⟨1137, "4.19000", "4.01000", "BAI 01", 419000, 401000⟩,
  ⟨1138, "4.19500", "3.91000", "OSTERHELD 86", 419500, 391000⟩,
  ⟨1139, "4.20000", "3.87000", "BAI 01", 420000, 387000⟩,
  ⟨1140, "4.20100", "3.73000", "OSTERHELD 86", 420100, 373000⟩,
  ⟨1141, "4.20800", "3.71000", "OSTERHELD 86", 420800, 371000⟩,
  ⟨1142, "4.21000", "3.20000", "BAI 01", 421000, 320000⟩,
  ⟨1143, "4.21200", "3.69000", "OSTERHELD 86", 421200, 369000⟩,
  ⟨1144, "4.21400", "3.55000", "OSTERHELD 86", 421400, 355000⟩,
  ⟨1145, "4.22000", "3.31000", "OSTERHELD 86", 422000, 331000⟩,
  ⟨1146, "4.22000", "3.62000", "BAI 01", 422000, 362000⟩,
  ⟨1147, "4.22600", "2.95000", "OSTERHELD 86", 422600, 295000⟩,
  ⟨1148, "4.23000", "3.21000", "BAI 01", 423000, 321000⟩,
  ⟨1149, "4.23200", "3.02000", "OSTERHELD 86", 423200, 302000⟩,
  ⟨1150, "4.23800", "3.06000", "OSTERHELD 86", 423800, 306000⟩,
  ⟨1151, "4.24000", "3.24000", "BAI 01", 424000, 324000⟩,
  ⟨1152, "4.24400", "3.02000", "OSTERHELD 86", 424400, 302000⟩
]

def rFile_11 : List RLine := [
  ⟨1153, "4.24500", "2.97000", "BAI 01", 424500, 297000⟩,
  ⟨1154, "4.25000", "2.71000", "BAI 01", 425000, 271000⟩,
  ⟨1155, "4.25000", "3.11000", "OSTERHELD 86", 425000, 311000⟩,
  ⟨1156, "4.25500", "2.88000", "BAI 01", 425500, 288000⟩,
  ⟨1157, "4.25600", "3.02000", "OSTERHELD 86", 425600, 302000⟩,
  ⟨1158, "4.26000", "2.97000", "BAI 01", 426000, 297000⟩,
  ⟨1159, "4.26200", "3.09000", "OSTERHELD 86", 426200, 309000⟩,
  ⟨1160, "4.26500", "3.04000", "BAI 01", 426500, 304000⟩,
  ⟨1161, "4.26800", "2.91000", "OSTERHELD 86", 426800, 291000⟩,
  ⟨1162, "4.27000", "3.26000", "BAI 01", 427000, 326000⟩,
  ⟨1163, "4.27400", "2.92000", "OSTERHELD 86", 427400, 292000⟩,
  ⟨1164, "4.28000", "3.07000", "OSTERHELD 86", 428000, 307000⟩,
  ⟨1165, "4.28000", "3.08000", "BAI 01", 428000, 308000⟩,
  ⟨1166, "4.29200", "2.98000", "OSTERHELD 86", 429200, 298000⟩,
  ⟨1167, "4.30000", "3.11000", "BAI 01", 430000, 311000⟩,
  ⟨1168, "4.30400", "3.34000", "OSTERHELD 86", 430400, 334000⟩,
  ⟨1169, "4.31600", "3.23000", "OSTERHELD 86", 431600, 323000⟩,
  ⟨1170, "4.32000", "2.96000", "BAI 01", 432000, 296000⟩,
  ⟨1171, "4.32800", "3.32000", "OSTERHELD 86", 432800, 332000⟩,
  ⟨1172, "4.34000", "3.27000", "BAI 01", 434000, 327000⟩,
  ⟨1173, "4.34000", "3.43000", "OSTERHELD 86", 434000, 343000⟩,
  ⟨1174, "4.35000", "3.49000", "BAI 01", 435000, 349000⟩,
  ⟨1175, "4.35200", "3.44000", "OSTERHELD 86", 435200, 344000⟩,
  ⟨1176, "4.36000", "3.47000", "BAI 01", 436000, 347000⟩,
  ⟨1177, "4.36400", "3.65000", "OSTERHELD 86", 436400, 365000⟩,
  ⟨1178, "4.37600", "3.75000", "OSTERHELD 86", 437600, 375000⟩,
  ⟨1179, "4.38000", "3.50000", "BAI 01", 438000, 350000⟩,
  ⟨1180, "4.38200", "3.86000", "OSTERHELD 86", 438200, 386000⟩,
  ⟨1181, "4.38800", "3.82000", "OSTERHELD 86", 438800, 382000⟩,
  ⟨1182, "4.39000", "3.48000", "BAI 01", 439000, 348000⟩,
  ⟨1183, "4.39400", "3.99000", "OSTERHELD 86", 439400, 399000⟩,
  ⟨1184, "4.40000", "3.91000", "BAI 01", 440000, 391000⟩,
  ⟨1185, "4.40000", "4.00000", "OSTERHELD 86", 440000, 400000⟩,
  ⟨1186, "4.40600", "3.79000", "OSTERHELD 86", 440600, 379000⟩,
  ⟨1187, "4.41000", "3.79000", "BAI 01", 441000, 379000⟩,
  ⟨1188, "4.41200", "3.94000", "OSTERHELD 86", 441200, 394000⟩,
  ⟨1189, "4.41800", "4.03000", "OSTERHELD 86", 441800, 403000⟩,
  ⟨1190, "4.42000", "3.68000", "BAI 01", 442000, 368000⟩,
  ⟨1191, "4.42400", "4.02000", "OSTERHELD 86", 442400, 402000⟩,
  ⟨1192, "4.43000", "4.02000", "BAI 01", 443000, 402000⟩,
  ⟨1193, "4.43000", "4.09000", "OSTERHELD 86", 443000, 409000⟩,
  ⟨1194, "4.43600", "4.05000", "OSTERHELD 86", 443600, 405000⟩,
  ⟨1195, "4.44000", "3.85000", "BAI 01", 444000, 385000⟩,
  ⟨1196, "4.44200", "3.89000", "OSTERHELD 86", 444200, 389000⟩,
  ⟨1197, "4.44800", "3.92000", "OSTERHELD 86", 444800, 392000⟩,
  ⟨1198, "4.45000", "3.75000", "BAI 01", 445000, 375000⟩,
  ⟨1199, "4.46000", "3.66000", "BAI 01", 446000, 366000⟩,
  ⟨1200, "4.46000", "3.85000", "OSTERHELD 86", 446000, 385000⟩,
  ⟨1201, "4.47200", "3.84000", "OSTERHELD 86", 447200, 384000⟩,
  ⟨1202, "4.48000", "3.54000", "BAI 01", 448000, 354000⟩,
  ⟨1203, "4.48400", "3.61000", "OSTERHELD 86", 448400, 361000⟩,
  ⟨1204, "4.49600", "3.72000", "OSTERHELD 86", 449600, 372000⟩,
  ⟨1205, "4.50000", "3.49000", "BAI 01", 450000, 349000⟩,
  ⟨1206, "4.52000", "3.25000", "BAI 01", 452000, 325000⟩,
  ⟨1207, "4.54000", "3.23000", "BAI 01", 454000, 323000⟩,
  ⟨1208, "4.56000", "3.62000", "BAI 01", 456000, 362000⟩,
  ⟨1209, "4.60000", "3.31000", "BAI 01", 460000, 331000⟩,
  ⟨1210, "4.60000", "3.58000", "BAI 00C", 460000, 358000⟩,
  ⟨1211, "+5.70", "selection", "Hadronic selection", 0, 0⟩,
  ⟨1212, "+0.75", "factor", "f factor", 0, 0⟩,
  ⟨1213, "+0.32", "background", "TAU-pair background", 0, 0⟩,
  ⟨1214, "+0.00", "from", "Background from Bhabha events", 0, 0⟩,
  ⟨1215, "+3.60", "efficiency", "Hadronic efficiency determination", 0, 0⟩,
  ⟨1216, "+0.50", "efficiency", "Trigger efficiency", 0, 0⟩,
  ⟨1217, "+4.10", "corrections", "Radiative corrections", 0, 0⟩,
  ⟨1218, "4.80000", "3.66000", "BAI 01", 480000, 366000⟩,
  ⟨1219, "5.00000", "3.42000", "EDWARDS 90", 500000, 342000⟩,
  ⟨1220, "5.00000", "3.47000", "BAI 00C", 500000, 347000⟩,
  ⟨1221, "+6.00", "selection", "Hadronic selection", 0, 0⟩,
  ⟨1222, "+1.26", "factor", "f factor", 0, 0⟩,
  ⟨1223, "+0.32", "background", "TAU-pair background", 0, 0⟩,
  ⟨1224, "+0.00", "from", "Background from Bhabha events", 0, 0⟩,
  ⟨1225, "+3.20", "efficiency", "Hadronic efficiency determination", 0, 0⟩,
  ⟨1226, "+0.50", "efficiency", "Trigger efficiency", 0, 0⟩,
  ⟨1227, "+3.80", "corrections", "Radiative corrections", 0, 0⟩,
  ⟨1228, "5.20000", "3.44000", "EDWARDS 90", 520000, 344000⟩,
  ⟨1229, "5.25000", "3.57000", "EDWARDS 90", 525000, 357000⟩,
  ⟨1230, "5.50000", "3.41000", "EDWARDS 90", 550000, 341000⟩,
  ⟨1231, "5.75000", "3.44000", "EDWARDS 90", 575000, 344000⟩,
  ⟨1232, "6.00000", "3.44000", "EDWARDS 90", 600000, 344000⟩,
  ⟨1233, "6.00000", "3.50000", "EDWARDS 90", 600000, 350000⟩,
  ⟨1234, "6.25000", "3.31000", "EDWARDS 90", 625000, 331000⟩,
  ⟨1235, "6.50000", "3.37000", "EDWARDS 90", 650000, 337000⟩,
  ⟨1236, "6.50000", "3.62000", "EDWARDS 90", 650000, 362000⟩,
  ⟨1237, "6.75000", "3.42000", "EDWARDS 90", 675000, 342000⟩,
  ⟨1238, "7.00000", "3.35000", "EDWARDS 90", 700000, 335000⟩,
  ⟨1239, "7.00000", "3.71000", "EDWARDS 90", 700000, 371000⟩,
  ⟨1240, "7.25000", "3.57000", "EDWARDS 90", 725000, 357000⟩,
  ⟨1241, "7.30000", "3.57000", "BLINOV 93", 730000, 357000⟩,
  ⟨1242, "7.40000", "3.86000", "BLINOV 93", 740000, 386000⟩,
  ⟨1243, "7.40000", "3.35000", "EDWARDS 90", 740000, 335000⟩,
  ⟨1244, "7.44000", "3.37000", "NICZYPORUK 82", 744000, 337000⟩,
  ⟨1245, "7.50000", "3.89000", "BLINOV 93", 750000, 389000⟩,
  ⟨1246, "7.60000", "3.57000", "BLINOV 93", 760000, 357000⟩,
  ⟨1247, "7.70000", "3.94000", "BLINOV 93", 770000, 394000⟩,
  ⟨1248, "7.80000", "3.59000", "BLINOV 93", 780000, 359000⟩,
  ⟨1249, "7.90000", "3.66000", "BLINOV 93", 790000, 366000⟩,
  ⟨1250, "8.00000", "3.67000", "BLINOV 93", 800000, 367000⟩,
  ⟨1251, "8.10000", "3.73000", "BLINOV 93", 810000, 373000⟩,
  ⟨1252, "8.20000", "3.64000", "BLINOV 93", 820000, 364000⟩
]

def rFile_12 : List RLine := [
  ⟨1253, "8.30000", "3.40000", "BLINOV 93", 830000, 340000⟩,
  ⟨1254, "8.40000", "3.63000", "BLINOV 93", 840000, 363000⟩,
  ⟨1255, "8.50000", "3.54000", "BLINOV 93", 850000, 354000⟩,
  ⟨1256, "8.60000", "3.66000", "BLINOV 93", 860000, 366000⟩,
  ⟨1257, "8.70000", "3.44000", "BLINOV 93", 870000, 344000⟩,
  ⟨1258, "8.80000", "3.53000", "BLINOV 93", 880000, 353000⟩,
  ⟨1259, "8.90000", "3.71000", "BLINOV 93", 890000, 371000⟩,
  ⟨1260, "8.91000", "3.42000", "NICZYPORUK 82", 891000, 342000⟩,
  ⟨1261, "9.00000", "3.67000", "BLINOV 93", 900000, 367000⟩,
  ⟨1262, "9.10000", "3.63000", "BLINOV 93", 910000, 363000⟩,
  ⟨1263, "9.20000", "3.57000", "BLINOV 93", 920000, 357000⟩,
  ⟨1264, "9.28000", "3.31000", "NICZYPORUK 82", 928000, 331000⟩,
  ⟨1265, "9.30000", "3.60000", "BLINOV 93", 930000, 360000⟩,
  ⟨1266, "9.36000", "3.46000", "ALBRECHT 91L", 936000, 346000⟩,
  ⟨1267, "9.39000", "3.49000", "JAKUBOWSKI 88", 939000, 349000⟩,
  ⟨1268, "9.40000", "3.41000", "BLINOV 93", 940000, 341000⟩,
  ⟨1269, "9.41500", "3.57000", "NICZYPORUK 82", 941500, 357000⟩,
  ⟨1270, "9.45000", "3.80000", "BOCK 80", 945000, 380000⟩,
  ⟨1271, "9.46000", "3.47000", "JAKUBOWSKI 88", 946000, 347000⟩,
  ⟨1272, "9.50000", "3.63000", "BLINOV 93", 950000, 363000⟩,
  ⟨1273, "9.51000", "3.73000", "ALBRECHT 82B", 951000, 373000⟩,
  ⟨1274, "9.60000", "3.55000", "BLINOV 93", 960000, 355000⟩,
  ⟨1275, "9.70000", "3.52000", "BLINOV 93", 970000, 352000⟩,
  ⟨1276, "9.80000", "3.58000", "BLINOV 93", 980000, 358000⟩,
  ⟨1277, "9.90000", "3.49000", "BLINOV 93", 990000, 349000⟩,
  ⟨1278, "10.00000", "3.68000", "BLINOV 93", 1000000, 368000⟩,
  ⟨1279, "10.04000", "3.60000", "BOCK 80", 1004000, 360000⟩,
  ⟨1280, "10.10000", "3.56000", "BLINOV 93", 1010000, 356000⟩,
  ⟨1281, "10.20000", "3.49000", "BLINOV 93", 1020000, 349000⟩,
  ⟨1282, "10.29500", "3.48000", "BLINOV 93", 1029500, 348000⟩,
  ⟨1283, "10.43000", "3.54000", "RICE 82B", 1043000, 354000⟩,
  ⟨1284, "10.49000", "3.77000", "GILES 84", 1049000, 377000⟩,
  ⟨1285, "10.52000", "3.56000", "AMMAR 97", 1052000, 356000⟩,
  ⟨1286, "11.09000", "3.85000", "RICE 82B", 1109000, 385000⟩,
  ⟨1287, "12.00000", "3.45000", "NAROSKA 87", 1200000, 345000⟩,
  ⟨1288, "12.00000", "3.47000", "ADEVA 86", 1200000, 347000⟩,
  ⟨1289, "12.00000", "3.80000", "ALTHOFF 84F", 1200000, 380000⟩,
  ⟨1290, "12.00000", "4.00000", "BRANDELIK 79F", 1200000, 400000⟩,
  ⟨1291, "13.00000", "5.40000", "BRANDELIK 79F", 1300000, 540000⟩,
  ⟨1292, "14.00000", "4.10000", "BEHREND 87D", 1400000, 410000⟩,
  ⟨1293, "14.00000", "4.14000", "ALTHOFF 84F", 1400000, 414000⟩,
  ⟨1294, "14.03000", "3.71000", "ADEVA 86", 1403000, 371000⟩,
  ⟨1295, "14.03000", "4.12000", "BRAUNSCHWEIG 90", 1403000, 412000⟩,
  ⟨1296, "+3.88", "'", "Luminosity+rad.corr.", 0, 0⟩,
  ⟨1297, "14.04000", "3.94000", "NAROSKA 87", 1404000, 394000⟩,
  ⟨1298, "17.00000", "3.10000", "BRANDELIK 79F", 1700000, 310000⟩,
  ⟨1299, "21.99000", "3.55000", "ADEVA 86", 2199000, 355000⟩,
  ⟨1300, "21.99000", "3.86000", "BRAUNSCHWEIG 90", 2199000, 386000⟩,
  ⟨1301, "+3.89", "'", "Luminosity+rad.corr.", 0, 0⟩,
  ⟨1302, "22.00000", "3.20000", "BRANDELIK 79F", 2200000, 320000⟩,
  ⟨1303, "22.00000", "3.86000", "BEHREND 87D", 2200000, 386000⟩,
  ⟨1304, "22.00000", "3.89000", "ALTHOFF 84F", 2200000, 389000⟩,
  ⟨1305, "22.00000", "4.11000", "NAROSKA 87", 2200000, 411000⟩,
  ⟨1306, "25.00000", "3.71000", "ALTHOFF 84F", 2500000, 371000⟩,
  ⟨1307, "25.00000", "4.02000", "ADEVA 86", 2500000, 402000⟩,
  ⟨1308, "25.01000", "4.23000", "NAROSKA 87", 2501000, 423000⟩,
  ⟨1309, "27.50000", "3.90000", "ALTHOFF 84F", 2750000, 390000⟩,
  ⟨1310, "27.55000", "3.90000", "BRANDELIK 79F", 2755000, 390000⟩,
  ⟨1311, "27.66000", "3.84000", "NAROSKA 87", 2766000, 384000⟩,
  ⟨1312, "29.00000", "3.92000", "VONZANTHIER 90", 2900000, 392000⟩,
  ⟨1313, "29.00000", "3.96000", "FERNANDEZ 85", 2900000, 396000⟩,
  ⟨1314, "29.93000", "3.54000", "NAROSKA 87", 2993000, 354000⟩,
  ⟨1315, "30.10000", "3.93000", "ALTHOFF 84F", 3010000, 393000⟩,
  ⟨1316, "30.38000", "3.84000", "NAROSKA 87", 3038000, 384000⟩,
  ⟨1317, "30.40000", "4.00000", "BRANDELIK 79F", 3040000, 400000⟩,
  ⟨1318, "30.61000", "4.14000", "ADEVA 86", 3061000, 414000⟩,
  ⟨1319, "31.10000", "3.65000", "ALTHOFF 84F", 3110000, 365000⟩,
  ⟨1320, "31.25000", "3.70000", "BRANDELIK 79F", 3125000, 370000⟩,
  ⟨1321, "31.29000", "3.82000", "NAROSKA 87", 3129000, 382000⟩,
  ⟨1322, "31.57000", "4.00000", "BARBER 79H", 3157000, 400000⟩,
  ⟨1323, "33.20000", "4.08000", "ALTHOFF 84F", 3320000, 408000⟩,
  ⟨1324, "33.79000", "3.85000", "ADEVA 86", 3379000, 385000⟩,
  ⟨1325, "33.80000", "3.73000", "BEHREND 87D", 3380000, 373000⟩,
  ⟨1326, "33.89000", "4.15000", "NAROSKA 87", 3389000, 415000⟩,
  ⟨1327, "34.00000", "4.11000", "ALTHOFF 84F", 3400000, 411000⟩,
  ⟨1328, "34.50000", "3.92000", "NAROSKA 87", 3450000, 392000⟩,
  ⟨1329, "34.61000", "3.77000", "ADEVA 86", 3461000, 377000⟩,
  ⟨1330, "34.70000", "4.07000", "ALTHOFF 84F", 3470000, 407000⟩,
  ⟨1331, "34.85000", "3.75000", "BARBER 82C", 3485000, 375000⟩,
  ⟨1332, "35.00000", "4.15000", "BRAUNSCHWEIG 90", 3500000, 415000⟩,
  ⟨1333, "+3.86", "'", "Luminosity+rad.corr.", 0, 0⟩,
  ⟨1334, "35.01000", "3.92000", "NAROSKA 87", 3501000, 392000⟩,
  ⟨1335, "35.10000", "3.93000", "ADEVA 86", 3510000, 393000⟩,
  ⟨1336, "35.45000", "3.92000", "NAROSKA 87", 3545000, 392000⟩,
  ⟨1337, "36.10000", "3.92000", "ALTHOFF 84F", 3610000, 392000⟩,
  ⟨1338, "36.31000", "3.87000", "ADEVA 86", 3631000, 387000⟩,
  ⟨1339, "36.38000", "3.70000", "NAROSKA 87", 3638000, 370000⟩,
  ⟨1340, "37.40000", "3.58000", "ADEVA 86", 3740000, 358000⟩,
  ⟨1341, "38.30000", "3.88000", "BEHREND 87D", 3830000, 388000⟩,
  ⟨1342, "38.38000", "4.02000", "ADEVA 86", 3838000, 402000⟩,
  ⟨1343, "40.32000", "4.04000", "NAROSKA 87", 4032000, 404000⟩,
  ⟨1344, "40.34000", "3.86000", "ADEVA 86", 4034000, 386000⟩,
  ⟨1345, "41.18000", "4.19000", "NAROSKA 87", 4118000, 419000⟩,
  ⟨1346, "41.40000", "4.04000", "ALTHOFF 84F", 4140000, 404000⟩,
  ⟨1347, "41.45000", "4.08000", "ALTHOFF 84H", 4145000, 408000⟩,
  ⟨1348, "41.50000", "4.01000", "BEHREND 87D", 4150000, 401000⟩,
  ⟨1349, "41.50000", "4.42000", "ADEVA 86", 4150000, 442000⟩,
  ⟨1350, "42.50000", "3.87000", "ADEVA 86", 4250000, 387000⟩,
  ⟨1351, "42.55000", "4.18000", "NAROSKA 87", 4255000, 418000⟩,
  ⟨1352, "43.46000", "3.73000", "ADEVA 86", 4346000, 373000⟩
]

def rFile_13 : List RLine := [
  ⟨1353, "43.50000", "3.95000", "BEHREND 87D", 4350000, 395000⟩,
  ⟨1354, "43.53000", "3.98000", "NAROSKA 87", 4353000, 398000⟩,
  ⟨1355, "43.70000", "4.11000", "BRAUNSCHWEIG 90", 4370000, 411000⟩,
  ⟨1356, "+3.89", "'", "Luminosity+rad.corr.", 0, 0⟩,
  ⟨1357, "44.20000", "4.22000", "ALTHOFF 84H", 4420000, 422000⟩,
  ⟨1358, "44.20000", "3.99000", "BEHREND 87D", 4420000, 399000⟩,
  ⟨1359, "44.23000", "4.13000", "ADEVA 86", 4423000, 413000⟩,
  ⟨1360, "44.41000", "3.96000", "NAROSKA 87", 4441000, 396000⟩,
  ⟨1361, "45.48000", "4.15000", "ADEVA 86", 4548000, 415000⟩,
  ⟨1362, "45.59000", "4.38000", "NAROSKA 87", 4559000, 438000⟩,
  ⟨1363, "46.00000", "4.07000", "BEHREND 87D", 4600000, 407000⟩,
  ⟨1364, "46.47000", "4.02000", "NAROSKA 87", 4647000, 402000⟩,
  ⟨1365, "46.47000", "4.40000", "ADEVA 86", 4647000, 440000⟩,
  ⟨1366, "46.60000", "4.18000", "BEHREND 87D", 4660000, 418000⟩,
  ⟨1367, "50.00000", "4.37000", "YOSHIDA 87", 5000000, 437000⟩,
  ⟨1368, "50.00000", "4.49000", "KUMITA 90", 5000000, 449000⟩,
  ⟨1369, "50.00000", "4.57000", "ADACHI 90", 5000000, 457000⟩,
  ⟨1370, "52.00000", "4.28000", "KUMITA 90", 5200000, 428000⟩,
  ⟨1371, "52.00000", "4.56000", "ADACHI 90", 5200000, 456000⟩,
  ⟨1372, "52.00000", "4.66000", "YOSHIDA 87", 5200000, 466000⟩,
  ⟨1373, "54.00000", "4.72000", "KUMITA 90", 5400000, 472000⟩,
  ⟨1374, "54.00000", "5.00000", "ADACHI 90", 5400000, 500000⟩,
  ⟨1375, "55.00000", "4.63000", "KUMITA 90", 5500000, 463000⟩,
  ⟨1376, "55.00000", "4.65000", "ADACHI 90", 5500000, 465000⟩,
  ⟨1377, "56.00000", "5.08000", "ADACHI 90", 5600000, 508000⟩,
  ⟨1378, "56.00000", "5.20000", "KUMITA 90", 5600000, 520000⟩,
  ⟨1379, "56.50000", "5.12000", "ADACHI 90", 5650000, 512000⟩,
  ⟨1380, "56.50000", "5.32000", "KUMITA 90", 5650000, 532000⟩,
  ⟨1381, "57.00000", "4.90000", "KUMITA 90", 5700000, 490000⟩,
  ⟨1382, "57.00000", "5.16000", "ADACHI 90", 5700000, 516000⟩,
  ⟨1383, "57.37000", "4.38000", "ABE 93B", 5737000, 438000⟩,
  ⟨1384, "57.77000", "4.89000", "MIYABAYASHI 95", 5777000, 489000⟩,
  ⟨1385, "57.97000", "4.78000", "ABE 93B", 5797000, 478000⟩,
  ⟨1386, "58.22000", "4.67000", "ABE 93B", 5822000, 467000⟩,
  ⟨1387, "58.29000", "5.34000", "ADACHI 90", 5829000, 534000⟩,
  ⟨1388, "58.47000", "4.24000", "ABE 93B", 5847000, 424000⟩,
  ⟨1389, "58.50000", "5.31000", "KUMITA 90", 5850000, 531000⟩,
  ⟨1390, "58.72000", "4.75000", "ABE 93B", 5872000, 475000⟩,
  ⟨1391, "58.97000", "5.52000", "ABE 93B", 5897000, 552000⟩,
  ⟨1392, "59.00000", "5.42000", "KUMITA 90", 5900000, 542000⟩,
  ⟨1393, "59.05000", "6.60000", "KUMITA 90", 5905000, 660000⟩,
  ⟨1394, "59.06000", "5.74000", "ADACHI 90", 5906000, 574000⟩,
  ⟨1395, "59.22000", "5.02000", "ABE 93B", 5922000, 502000⟩,
  ⟨1396, "59.47000", "5.38000", "ABE 93B", 5947000, 538000⟩,
  ⟨1397, "59.84000", "4.66000", "ABE 93B", 5984000, 466000⟩,
  ⟨1398, "60.00000", "5.31000", "ADACHI 90", 6000000, 531000⟩,
  ⟨1399, "60.00000", "5.83000", "KUMITA 90", 6000000, 583000⟩,
  ⟨1400, "60.80000", "5.57000", "KUMITA 90", 6080000, 557000⟩,
  ⟨1401, "60.80000", "5.66000", "ADACHI 90", 6080000, 566000⟩,
  ⟨1402, "61.40000", "5.44000", "KUMITA 90", 6140000, 544000⟩,
  ⟨1403, "61.40000", "5.86000", "ADACHI 90", 6140000, 586000⟩,
  ⟨1404, "63.60000", "6.10000", "ABE 90", 6360000, 610000⟩,
  ⟨1405, "64.00000", "5.80000", "ABE 90", 6400000, 580000⟩,
  ⟨1406, "88.22300", "481.73600", "ABREU 94", 8822300, 48173600⟩,
  ⟨1407, "+0.40", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1408, "88.22300", "495.71500", "BUSKULIC 93", 8822300, 49571500⟩,
  ⟨1409, "88.22400", "497.89600", "ALEXANDER 91C", 8822400, 49789600⟩,
  ⟨1410, "+0.80", "luminosity", "Absolute luminosity analysis for 1990 run", 0, 0⟩,
  ⟨1411, "88.23100", "479.78800", "ACCIARRI 94", 8823100, 47978800⟩,
  ⟨1412, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1413, "88.27800", "543.49400", "ALEXANDER 91C", 8827800, 54349400⟩,
  ⟨1414, "88.46400", "560.75900", "ABREU 94", 8846400, 56075900⟩,
  ⟨1415, "+0.20", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1416, "88.46400", "595.60300", "BUSKULIC 93", 8846400, 59560300⟩,
  ⟨1417, "88.48000", "568.84000", "ACCIARRI 94", 8848000, 56884000⟩,
  ⟨1418, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1419, "88.48100", "583.04100", "ACTON 93C", 8848100, 58304100⟩,
  ⟨1420, "89.21700", "952.90400", "BUSKULIC 93", 8921700, 95290400⟩,
  ⟨1421, "89.22200", "961.05400", "ABREU 94", 8922200, 96105400⟩,
  ⟨1422, "+0.40", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1423, "89.22600", "955.61300", "ALEXANDER 91C", 8922600, 95561300⟩,
  ⟨1424, "+0.80", "luminosity", "Absolute luminosity analysis for 1990 run", 0, 0⟩,
  ⟨1425, "89.23600", "966.31100", "ACCIARRI 94", 8923600, 96631100⟩,
  ⟨1426, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1427, "89.28300", "1100.60000", "ALEXANDER 91C", 8928300, 110060000⟩,
  ⟨1428, "89.45500", "1146.13000", "ABREU 94", 8945500, 114613000⟩,
  ⟨1429, "+0.20", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1430, "89.45500", "1148.42000", "BUSKULIC 93", 8945500, 114842000⟩,
  ⟨1431, "89.47000", "1165.30000", "ACCIARRI 94", 8947000, 116530000⟩,
  ⟨1432, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1433, "89.47200", "1163.15000", "ACTON 93C", 8947200, 116315000⟩,
  ⟨1434, "90.20800", "2118.07000", "ABREU 94", 9020800, 211807000⟩,
  ⟨1435, "+0.20", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1436, "90.21200", "2162.19000", "BUSKULIC 93", 9021200, 216219000⟩,
  ⟨1437, "90.21700", "2135.18000", "ABREU 94", 9021700, 213518000⟩,
  ⟨1438, "+0.40", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1439, "90.21700", "2205.20000", "BUSKULIC 93", 9021700, 220520000⟩,
  ⟨1440, "90.22600", "2223.58000", "ALEXANDER 91C", 9022600, 222358000⟩,
  ⟨1441, "+0.80", "luminosity", "Absolute luminosity analysis for 1990 run", 0, 0⟩,
  ⟨1442, "90.22700", "2173.78000", "ACTON 93C", 9022700, 217378000⟩,
  ⟨1443, "90.22800", "2160.79000", "ACCIARRI 94", 9022800, 216079000⟩,
  ⟨1444, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1445, "90.23800", "2217.19000", "ACCIARRI 94", 9023800, 221719000⟩,
  ⟨1446, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1447, "90.24000", "2235.15000", "ABREU 94", 9024000, 223515000⟩,
  ⟨1448, "+0.20", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1449, "90.28400", "2324.57000", "ALEXANDER 91C", 9028400, 232457000⟩,
  ⟨1450, "91.03400", "3517.02000", "ALEXANDER 91C", 9103400, 351702000⟩,
  ⟨1451, "91.20700", "3540.10000", "BUSKULIC 93", 9120700, 354010000⟩,
  ⟨1452, "91.20800", "3483.05000", "ABREU 94", 9120800, 348305000⟩
]

def rFile_14 : List RLine := [
  ⟨1453, "+0.20", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1454, "91.21500", "3522.12000", "BUSKULIC 93", 9121500, 352212000⟩,
  ⟨1455, "91.21700", "3530.68000", "ABREU 94", 9121700, 353068000⟩,
  ⟨1456, "+0.40", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1457, "91.22200", "3504.57000", "ACCIARRI 94", 9122200, 350457000⟩,
  ⟨1458, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1459, "91.22300", "3488.01000", "ALEXANDER 91C", 9122300, 348801000⟩,
  ⟨1460, "+0.80", "luminosity", "Absolute luminosity analysis for 1990 run", 0, 0⟩,
  ⟨1461, "91.22300", "3521.54000", "ACTON 93C", 9122300, 352154000⟩,
  ⟨1462, "91.23000", "3514.35000", "ACCIARRI 94", 9123000, 351435000⟩,
  ⟨1463, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1464, "91.23800", "3533.22000", "BUSKULIC 93", 9123800, 353322000⟩,
  ⟨1465, "91.23900", "3455.58000", "ABREU 94", 9123900, 345558000⟩,
  ⟨1466, "+0.20", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1467, "91.25400", "3506.32000", "ACCIARRI 94", 9125400, 350632000⟩,
  ⟨1468, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1469, "91.25400", "3507.51000", "ACTON 93C", 9125400, 350751000⟩,
  ⟨1470, "91.28000", "3494.95000", "ABREU 94G", 9128000, 349495000⟩,
  ⟨1471, "91.28900", "3539.51000", "ALEXANDER 91C", 9128900, 353951000⟩,
  ⟨1472, "91.29400", "3490.49000", "ACCIARRI 94", 9129400, 349049000⟩,
  ⟨1473, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1474, "91.52900", "3243.08000", "ALEXANDER 91C", 9152900, 324308000⟩,
  ⟨1475, "91.95200", "2609.17000", "BUSKULIC 93", 9195200, 260917000⟩,
  ⟨1476, "91.95300", "2554.03000", "ABREU 94", 9195300, 255403000⟩,
  ⟨1477, "+0.20", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1478, "91.96700", "2532.80000", "ACCIARRI 94", 9196700, 253280000⟩,
  ⟨1479, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1480, "91.96900", "2536.96000", "ACTON 93C", 9196900, 253696000⟩,
  ⟨1481, "92.20700", "2140.88000", "BUSKULIC 93", 9220700, 214088000⟩,
  ⟨1482, "92.20900", "2114.61000", "ABREU 94", 9220900, 211461000⟩,
  ⟨1483, "+0.40", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1484, "92.21500", "2077.76000", "ALEXANDER 91C", 9221500, 207776000⟩,
  ⟨1485, "+0.80", "luminosity", "Absolute luminosity analysis for 1990 run", 0, 0⟩,
  ⟨1486, "92.22600", "2150.43000", "ACCIARRI 94", 9222600, 215043000⟩,
  ⟨1487, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1488, "92.28200", "2052.25000", "ALEXANDER 91C", 9228200, 205225000⟩,
  ⟨1489, "92.56200", "1522.97000", "ALEXANDER 91C", 9256200, 152297000⟩,
  ⟨1490, "92.95200", "1237.94000", "BUSKULIC 93", 9295200, 123794000⟩,
  ⟨1491, "92.95300", "1197.88000", "ABREU 94", 9295300, 119788000⟩,
  ⟨1492, "+0.20", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1493, "92.96600", "1222.09000", "ACCIARRI 94", 9296600, 122209000⟩,
  ⟨1494, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1495, "92.96800", "1193.67000", "ACTON 93C", 9296800, 119367000⟩,
  ⟨1496, "93.20800", "1019.13000", "ABREU 94", 9320800, 101913000⟩,
  ⟨1497, "+0.40", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1498, "93.20900", "1010.82000", "BUSKULIC 93", 9320900, 101082000⟩,
  ⟨1499, "93.22000", "996.79000", "ALEXANDER 91C", 9322000, 99679000⟩,
  ⟨1500, "+0.80", "luminosity", "Absolute luminosity analysis for 1990 run", 0, 0⟩,
  ⟨1501, "93.22800", "999.44100", "ACCIARRI 94", 9322800, 99944100⟩,
  ⟨1502, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1503, "93.28600", "940.59200", "ALEXANDER 91C", 9328600, 94059200⟩,
  ⟨1504, "93.70100", "760.80100", "BUSKULIC 93", 9370100, 76080100⟩,
  ⟨1505, "93.70200", "750.98700", "ABREU 94", 9370200, 75098700⟩,
  ⟨1506, "+0.20", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1507, "93.71600", "751.54900", "ACCIARRI 94", 9371600, 75154900⟩,
  ⟨1508, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1509, "93.71700", "740.27200", "ACTON 93C", 9371700, 74027200⟩,
  ⟨1510, "94.20200", "540.99700", "BUSKULIC 93", 9420200, 54099700⟩,
  ⟨1511, "94.20200", "552.75000", "ABREU 94", 9420200, 55275000⟩,
  ⟨1512, "+0.40", "normalization", "Additional normalization systematic uncertainty come from efficiencies and background", 0, 0⟩,
  ⟨1513, "94.21900", "543.83300", "ALEXANDER 91C", 9421900, 54383300⟩,
  ⟨1514, "+0.80", "luminosity", "Absolute luminosity analysis for 1990 run", 0, 0⟩,
  ⟨1515, "94.22300", "555.94500", "ACCIARRI 94", 9422300, 55594500⟩,
  ⟨1516, "+0.60", "systematic", "Normalization systematic error for 1990 data due to the uncertaintyin the luminosity measurements", 0, 0⟩,
  ⟨1517, "94.27700", "519.56700", "ALEXANDER 91C", 9427700, 51956700⟩,
  ⟨1518, "95.03600", "399.90000", "ALEXANDER 91C", 9503600, 39990000⟩,
  ⟨1519, "130.00000", "14.39440", "ACCIARRI 99M", 13000000, 1439440⟩,
  ⟨1520, "130.12000", "13.65550", "ABBIENDI 98", 13012000, 1365550⟩,
  ⟨1521, "130.20000", "12.28570", "BARATE 99D", 13020000, 1228570⟩,
  ⟨1522, "130.20000", "14.08740", "ABREU 99", 13020000, 1408740⟩,
  ⟨1523, "136.08000", "12.68450", "ABBIENDI 98", 13608000, 1268450⟩,
  ⟨1524, "136.10000", "12.66960", "ACCIARRI 99M", 13610000, 1266960⟩,
  ⟨1525, "136.20000", "11.20450", "BARATE 99D", 13620000, 1120450⟩,
  ⟨1526, "136.20000", "12.40500", "ABREU 99", 13620000, 1240500⟩,
  ⟨1527, "161.30000", "10.22310", "ACCIARRI 99M", 16130000, 1022310⟩,
  ⟨1528, "161.30000", "11.20980", "ABREU 99", 16130000, 1120980⟩,
  ⟨1529, "161.30000", "8.20598", "BARATE 99D", 16130000, 820598⟩,
  ⟨1530, "172.10000", "8.26982", "BARATE 99D", 17210000, 826982⟩,
  ⟨1531, "172.10000", "9.49158", "ABREU 99", 17210000, 949158⟩,
  ⟨1532, "172.30000", "8.85453", "ACCIARRI 99M", 17230000, 885453⟩,
  ⟨1533, "182.69000", "8.38606", "ABBIENDI 98", 18269000, 838606⟩,
  ⟨1534, "182.70000", "7.68265", "BARATE 99D", 18270000, 768265⟩,
  ⟨1535, "182.70000", "8.74079", "ACCIARRI 99M", 18270000, 874079⟩,
  ⟨1536, "188.63000", "8.34481", "ABBIENDI 99J", 18863000, 834481⟩,
  ⟨1537, "188.70000", "8.57479", "ACCIARRI 99M", 18870000, 857479⟩
]

def rFile : List RLine := rFile_0 ++ rFile_1 ++ rFile_2 ++ rFile_3 ++ rFile_4 ++ rFile_5 ++ rFile_6 ++ rFile_7 ++ rFile_8 ++ rFile_9 ++ rFile_10 ++ rFile_11 ++ rFile_12 ++ rFile_13 ++ rFile_14

/-- The colour program's points: lines whose first token is a decimal (`^\s*\d+\.\d+\s`). -/
def points : List RLine := rFile.filter (fun l => isDecimalTok l.tok)
def seriesNames : List String := (points.map (·.series)).dedup
/-- The selected `Z` peak points (C220): E(cm) in `[91.034, 91.294]` GeV. -/
def peakPoints : List RLine := points.filter (fun p => decide (9103400 ≤ p.ecm) && decide (p.ecm ≤ 9129400))

/-- `evidence/III-pat/properties_mesons.md` lines 161 to 180, the first 40 characters of each, verbatim: the S009T block and the line that ends it. -/
def s009tLines : List TextLine := [
  ⟨161, "#### S009T · pi0 MEAN LIFE · data type T"⟩,
  ⟨162, "Listing note (h): Most experiments measu"⟩,
  ⟨163, "Summary value, 2026 edition: (8.43+-0.13"⟩,
  ⟨164, "Measurements in the listing: 9. A = used"⟩,
  ⟨165, "- LARIN 2020 · SCI 368 506 (2020) · doi:"⟩,
  ⟨166, "- BYCHKOV 2009 · PRL 103 051802 (2009) ·"⟩,
  ⟨167, "- WILLIAMS 1988 · PR D38 1365 (1988) · d"⟩,
  ⟨168, "- ATHERTON 1985 · PL 158B 81 (1985) · do"⟩,
  ⟨169, "- BROWMAN 1974 · PRL 33 1400 (1974) · do"⟩,
  ⟨170, "- LARIN 2011 · PRL 106 162303 (2011) · d"⟩,
  ⟨171, "- BELLETTINI 1970 · NC 66A 243 (1970) · "⟩,
  ⟨172, "- KRYSHKIN 1970 · JETP 30 1037 (1970) · "⟩,
  ⟨173, "- BELLETTINI 1965B · NC 40A 1139 (1965) "⟩,
  ⟨174, "  Note 1: LARIN 2020 reported this lifet"⟩,
  ⟨175, "  Note 2: BYCHKOV 2009 obtains this usin"⟩,
  ⟨176, "  Note 3: WILLIAMS 1988 gives Gamma(gamm"⟩,
  ⟨177, "  Note 4: BROWMAN 1974 gives a pi0 width"⟩,
  ⟨178, "  Note 5: LARIN 2011 reported Gamma(pi0 "⟩,
  ⟨179, ""⟩,
  ⟨180, "#### S009225 · pi0 ELECTROMAGNETIC FORM "⟩
]

/-- `evidence/III-pat/searches.md` lines 612 to 893, the first 40 characters of each, verbatim: the S027 block and the line that ends it. -/
def s027Lines_0 : List TextLine := [
  ⟨612, "## S027 · Free Quark Searches"⟩,
  ⟨613, ""⟩,
  ⟨614, "#### S027C · Quark Production Cross Sect"⟩,
  ⟨615, "Summary value, 2026 edition: none given "⟩,
  ⟨616, "Measurements in the listing: 29. A = use"⟩,
  ⟨617, "- CHATRCHYAN 2013AR · PR D87 092008 (201"⟩,
  ⟨618, "- CHATRCHYAN 2013AR · PR D87 092008 (201"⟩,
  ⟨619, "- ABREU 1997D · PL B396 315 (1997) · doi"⟩,
  ⟨620, "- ABE 1992J · PR D46 1889 (1992) · doi:1"⟩,
  ⟨621, "- ABE 1992J · PR D46 1889 (1992) · doi:1"⟩,
  ⟨622, "- HE 1991 · PR C44 1672 (1991) · doi:10."⟩,
  ⟨623, "- HE 1991 · PR C44 1672 (1991) · doi:10."⟩,
  ⟨624, "- BERGSMA 1984B · ZPHY C24 217 (1984) · "⟩,
  ⟨625, "- AUBERT 1983C · PL 133B 461 (1983) · do"⟩,
  ⟨626, "- BUSSIERE 1980 · NP B174 1 (1980) · doi"⟩,
  ⟨627, "- STEVENSON 1979 · PR D20 82 (1979) · do"⟩,
  ⟨628, "- BASILE 1978 · NC 45A 171 (1978) · doi:"⟩,
  ⟨629, "- ANTREASYAN 1977 · PRL 39 513 (1977) · "⟩,
  ⟨630, "- FABJAN 1975 · NP B101 349 (1975) · doi"⟩,
  ⟨631, "- NASH 1974 · PRL 32 858 (1974) · doi:10"⟩,
  ⟨632, "- ALPER 1973 · PL 46B 265 (1973) · doi:1"⟩,
  ⟨633, "- LEIPUNER 1973 · PRL 31 1226 (1973) · d"⟩,
  ⟨634, "- BOTT 1972 · PL 40B 693 (1972) · doi:10"⟩,
  ⟨635, "- ANTIPOV 1971 · NP B29 374 (1971) · doi"⟩,
  ⟨636, "- ALLABY 1969B · NC 64A 75 (1969) · doi:"⟩,
  ⟨637, "- ANTIPOV 1969 · PL 29B 245 (1969) · doi"⟩,
  ⟨638, "- ANTIPOV 1969B · PL 30B 576 (1969) · do"⟩,
  ⟨639, "- DORFAN 1965 · PRL 14 999 (1965) · doi:"⟩,
  ⟨640, "- FRANZINI 1965B · PRL 14 196 (1965) · d"⟩,
  ⟨641, "- BINGHAM 1964 · PL 9 201 (1964) · doi:1"⟩,
  ⟨642, "- BLUM 1964 · PRL 13 353A (1964) · doi:1"⟩,
  ⟨643, "- HAGOPIAN 1964 · PRL 13 280 (1964) · do"⟩,
  ⟨644, "- LEIPUNER 1964 · PRL 12 423 (1964) · do"⟩,
  ⟨645, "- MORRISON 1964 · PL 9 199 (1964) · doi:"⟩,
  ⟨646, "  Note 1: CHATRCHYAN 2013AR limits assum"⟩,
  ⟨647, "  Note 2: ABE 1992J flux limits decrease"⟩,
  ⟨648, "  Note 3: HE 1991 limits are for charges"⟩,
  ⟨649, "  Note 4: Hadronic or leptonic quarks."⟩,
  ⟨650, "  Note 5: Cross section cm**2/GeV**2."⟩,
  ⟨651, "  Note 6: 3E-5 <lifetime <1E-3 s."⟩,
  ⟨652, "  Note 7: Includes BOTT 1972 results."⟩,
  ⟨653, "  Note 8: Assumes isotropic cm productio"⟩,
  ⟨654, "  Note 9: Cross section inferred from fl"⟩,
  ⟨655, ""⟩,
  ⟨656, "#### S027D · Quark Differential Producti"⟩,
  ⟨657, "Summary value, 2026 edition: none given "⟩,
  ⟨658, "Measurements in the listing: 8. A = used"⟩,
  ⟨659, "- BALDIN 1976 · SJNP 22 264 (1976) · doi"⟩,
  ⟨660, "- ALBROW 1975 · NP B97 189 (1975) · doi:"⟩,
  ⟨661, "- JOVANOVICH 1975 · PL 56B 105 (1975) · "⟩,
  ⟨662, "- GALIK 1974 · PR D9 1856 (1974) · doi:1"⟩,
  ⟨663, "- NASH 1974 · PRL 32 858 (1974) · doi:10"⟩,
  ⟨664, "- ANTIPOV 1971 · NP B29 374 (1971) · doi"⟩,
  ⟨665, "- ALLABY 1969B · NC 64A 75 (1969) · doi:"⟩,
  ⟨666, "- ANTIPOV 1969B · PL 30B 576 (1969) · do"⟩,
  ⟨667, "  Note 1: Cross section in cm**2/sr/equi"⟩,
  ⟨668, ""⟩,
  ⟨669, "#### S027FR · Quark Flux -- Accelerator "⟩,
  ⟨670, "Listing note (h): The definition of FLUX"⟩,
  ⟨671, "Summary value, 2026 edition: none given "⟩,
  ⟨672, "Measurements in the listing: 70. A = use"⟩,
  ⟨673, "- HUENTRUP 1996 · PR C53 358 (1996) · do"⟩,
  ⟨674, "- HUENTRUP 1996 · PR C53 358 (1996) · do"⟩,
  ⟨675, "- AKERS 1995R · ZPHY C67 203 (1995) · do"⟩,
  ⟨676, "- AKERS 1995R · ZPHY C67 203 (1995) · do"⟩,
  ⟨677, "- AKERS 1995R · ZPHY C67 203 (1995) · do"⟩,
  ⟨678, "- AKERS 1995R · ZPHY C67 203 (1995) · do"⟩,
  ⟨679, "- BUSKULIC 1993C · PL B303 198 (1993) · "⟩,
  ⟨680, "- BUSKULIC 1993C · PL B303 198 (1993) · "⟩,
  ⟨681, "- BUSKULIC 1993C · PL B303 198 (1993) · "⟩,
  ⟨682, "- BUSKULIC 1993C · PL B303 198 (1993) · "⟩,
  ⟨683, "- BUSKULIC 1993C · PL B303 198 (1993) · "⟩,
  ⟨684, "- BUSKULIC 1993C · PL B303 198 (1993) · "⟩,
  ⟨685, "- BUSKULIC 1993C · PL B303 198 (1993) · "⟩,
  ⟨686, "- BUSKULIC 1993C · PL B303 198 (1993) · "⟩,
  ⟨687, "- CECCHINI 1993 · ASP 1 369 (1993) · doi"⟩,
  ⟨688, "- GHOSH 1992 · NC 105A 99 (1992) · doi:1"⟩,
  ⟨689, "- BASILE 1991 · NC 104A 405 (1991) · doi"⟩,
  ⟨690, "- BASILE 1991 · NC 104A 405 (1991) · doi"⟩,
  ⟨691, "- BASILE 1991 · NC 104A 405 (1991) · doi"⟩,
  ⟨692, "- BASILE 1991 · NC 104A 405 (1991) · doi"⟩,
  ⟨693, "- HE 1991 · PR C44 1672 (1991) · doi:10."⟩,
  ⟨694, "- HE 1991 · PR C44 1672 (1991) · doi:10."⟩,
  ⟨695, "- MATIS 1991 · NP A525 513 (1991) · doi:"⟩,
  ⟨696, "- MATIS 1991 · NP A525 513 (1991) · doi:"⟩,
  ⟨697, "- MATIS 1991 · NP A525 513 (1991) · doi:"⟩,
  ⟨698, "- MATIS 1991 · NP A525 513 (1991) · doi:"⟩,
  ⟨699, "- MATIS 1991 · NP A525 513 (1991) · doi:"⟩,
  ⟨700, "- MATIS 1991 · NP A525 513 (1991) · doi:"⟩,
  ⟨701, "- ADACHI 1990C · PL B244 352 (1990) · do"⟩,
  ⟨702, "- ADACHI 1990C · PL B244 352 (1990) · do"⟩,
  ⟨703, "- BOWCOCK 1989B · PR D40 263 (1989) · do"⟩,
  ⟨704, "- CALLOWAY 1989 · PL B232 549 (1989) · d"⟩,
  ⟨705, "- CALLOWAY 1989 · PL B232 549 (1989) · d"⟩,
  ⟨706, "- CALLOWAY 1989 · PL B232 549 (1989) · d"⟩,
  ⟨707, "- MATIS 1989 · PR D39 1851 (1989) · doi:"⟩,
  ⟨708, "- MATIS 1989 · PR D39 1851 (1989) · doi:"⟩,
  ⟨709, "- MATIS 1989 · PR D39 1851 (1989) · doi:"⟩,
  ⟨710, "- MATIS 1989 · PR D39 1851 (1989) · doi:"⟩,
  ⟨711, "- NAKAMURA 1989 · PR D39 1261 (1989) · d"⟩
]

def s027Lines_1 : List TextLine := [
  ⟨712, "- ALLASIA 1988 · PR D37 219 (1988) · doi"⟩,
  ⟨713, "- HOFFMANN 1988 · PL B200 583 (1988) · d"⟩,
  ⟨714, "- HOFFMANN 1988 · PL B200 583 (1988) · d"⟩,
  ⟨715, "- GERBIER 1987 · PRL 59 2535 (1987) · do"⟩,
  ⟨716, "- LYONS 1987 · ZPHY C36 363 (1987) · doi"⟩,
  ⟨717, "- SHAW 1987 · PR D36 3533 (1987) · doi:1"⟩,
  ⟨718, "- ABACHI 1986C · PR D33 2733 (1986) · do"⟩,
  ⟨719, "- ALBRECHT 1985G · PL 156B 134 (1985) · "⟩,
  ⟨720, "- BANNER 1985 · PL 156B 129 (1985) · doi"⟩,
  ⟨721, "- AIHARA 1984 · PRL 52 168 (1984) · doi:"⟩,
  ⟨722, "- AIHARA 1984B · PRL 52 2332 (1984) · do"⟩,
  ⟨723, "- BARWICK 1984 · PR D30 691 (1984) · doi"⟩,
  ⟨724, "- BONDAR 1984 · JETPL 40 1265 (1984) · d"⟩,
  ⟨725, "- GURYN 1984 · PL 139B 313 (1984) · doi:"⟩,
  ⟨726, "- BANNER 1983 · PL 121B 187 (1983) · doi"⟩,
  ⟨727, "- LINDGREN 1983 · PRL 51 1621 (1983) · d"⟩,
  ⟨728, "- PRICE 1983 · PRL 50 566 (1983) · doi:1"⟩,
  ⟨729, "- MARINI 1982B · PRL 48 1649 (1982) · do"⟩,
  ⟨730, "- ROSS 1982 · PL 118B 199 (1982) · doi:1"⟩,
  ⟨731, "- WEISS 1981 · PL 101B 439 (1981) · doi:"⟩,
  ⟨732, "- BARTEL 1980 · ZPHY C6 295 (1980) · doi"⟩,
  ⟨733, "- BASILE 1980 · LNC 29 251 (1980) · doi:"⟩,
  ⟨734, "- BOZZOLI 1979 · NP B159 363 (1979) · do"⟩,
  ⟨735, "- BASILE 1978 · NC 45A 171 (1978) · doi:"⟩,
  ⟨736, "- BASILE 1978B · NC 45A 281 (1978) · doi"⟩,
  ⟨737, "- BASILE 1977 · NC 40A 41 (1977) · doi:1"⟩,
  ⟨738, "- FABJAN 1975 · NP B101 349 (1975) · doi"⟩,
  ⟨739, "- GALIK 1974 · PR D9 1856 (1974) · doi:1"⟩,
  ⟨740, "- BELLAMY 1968 · PR 166 1391 (1968) · do"⟩,
  ⟨741, "- BATHOW 1967 · PL 25B 163 (1967) · doi:"⟩,
  ⟨742, "- FOSS 1967 · PL 25B 166 (1967) · doi:10"⟩,
  ⟨743, "  Note 1: HUENTRUP 1996 quote 95% CL lim"⟩,
  ⟨744, "  Note 2: BUSKULIC 1993C limits for incl"⟩,
  ⟨745, "  Note 3: CECCHINI 1993 limit at 90%CL f"⟩,
  ⟨746, "  Note 4: GHOSH 1992 reports measurement"⟩,
  ⟨747, "  Note 5: Hadronic quark."⟩,
  ⟨748, "  Note 6: Leptonic quark."⟩,
  ⟨749, "  Note 7: HE 1991 limits are for charges"⟩,
  ⟨750, "  Note 8: The limits apply to projectile"⟩,
  ⟨751, "  Note 9: The limits apply to projectile"⟩,
  ⟨752, "  Note 10: Flux limits and mass range de"⟩,
  ⟨753, "  Note 11: Bound to nuclei."⟩,
  ⟨754, "  Note 12: Quark lifetimes >1E-8 s."⟩,
  ⟨755, "  Note 13: One candidate m <0.17 GeV."⟩,
  ⟨756, ""⟩,
  ⟨757, "#### S027F · Quark Flux -- Cosmic Ray Se"⟩,
  ⟨758, "Listing note (h): Shielding values follo"⟩,
  ⟨759, "Summary value, 2026 edition: none given "⟩,
  ⟨760, "Measurements in the listing: 61. A = use"⟩,
  ⟨761, "- ALEMANNO 2022 · PR D106 063026 (2022) "⟩,
  ⟨762, "- AGNESE 2015 · PRL 114 111302 (2015) · "⟩,
  ⟨763, "- AMBROSIO 2000C · PR D62 052003 (2000) "⟩,
  ⟨764, "- MORI 1991 · PR D43 2843 (1991) · doi:1"⟩,
  ⟨765, "- MORI 1991 · PR D43 2843 (1991) · doi:1"⟩,
  ⟨766, "- WADA 1988 · NC 11C 229 (1988) · doi:10"⟩,
  ⟨767, "- WADA 1988 · NC 11C 229 (1988) · doi:10"⟩,
  ⟨768, "- WADA 1986 · NC 9C 358 (1986) · doi:10."⟩,
  ⟨769, "- KAWAGOE 1984B · LNC 41 604 (1984) · do"⟩,
  ⟨770, "- WADA 1984B · LNC 40 329 (1984) · doi:1"⟩,
  ⟨771, "- WADA 1984B · LNC 40 329 (1984) · doi:1"⟩,
  ⟨772, "- MASHIMO 1983 · PL 128B 327 (1983) · do"⟩,
  ⟨773, "- MARINI 1982 · PR D26 1777 (1982) · doi"⟩,
  ⟨774, "- MASHIMO 1982 · JPSJ 51 3067 (1982) · d"⟩,
  ⟨775, "- NAPOLITANO 1982 · PR D25 2837 (1982) ·"⟩,
  ⟨776, "- YOCK 1978 · PR D18 641 (1978) · doi:10"⟩,
  ⟨777, "- BRIATORE 1976 · NC 31A 553 (1976) · do"⟩,
  ⟨778, "- HAZEN 1975 · NP B95 189 (1975) · doi:1"⟩,
  ⟨779, "- KRISOR 1975 · NC 27A 132 (1975) · doi:"⟩,
  ⟨780, "- CLARK 1974B · PR D10 2721 (1974) · doi"⟩,
  ⟨781, "- KIFUNE 1974 · JPSJ 36 629 (1974) · doi"⟩,
  ⟨782, "- ASHTON 1973 · JP A6 577 (1973) · doi:1"⟩,
  ⟨783, "- HICKS 1973B · NC 14A 65 (1973) · doi:1"⟩,
  ⟨784, "- BEAUCHAMP 1972 · PR D6 1211 (1972) · d"⟩,
  ⟨785, "- BOHM 1972B · PRL 28 326 (1972) · doi:1"⟩,
  ⟨786, "- COX 1972 · PR D6 1203 (1972) · doi:10."⟩,
  ⟨787, "- CROUCH 1972 · PR D5 2667 (1972) · doi:"⟩,
  ⟨788, "- DARDO 1972 · NC 9A 319 (1972) · doi:10"⟩,
  ⟨789, "- EVANS 1972 · PRSE A70 143 (1972) · doi"⟩,
  ⟨790, "- TONWAR 1972 · JP A5 569 (1972) · doi:1"⟩,
  ⟨791, "- CHIN 1971 · NC 2A 419 (1971) · doi:10."⟩,
  ⟨792, "- CLARK 1971B · PRL 27 51 (1971) · doi:1"⟩,
  ⟨793, "- HAZEN 1971 · PRL 26 582 (1971) · doi:1"⟩,
  ⟨794, "- BOSIA 1970 · NC 66A 167 (1970) · doi:1"⟩,
  ⟨795, "- CHU 1970 · PRL 24 917 (1970) · doi:10."⟩,
  ⟨796, "- FAISSNER 1970B · PRL 24 1357 (1970) · "⟩,
  ⟨797, "- KRIDER 1970 · PR D1 835 (1970) · doi:1"⟩,
  ⟨798, "- CAIRNS 1969 · PR 186 1394 (1969) · doi"⟩,
  ⟨799, "- FUKUSHIMA 1969 · PR 178 2058 (1969) · "⟩,
  ⟨800, "- MCCUSKER 1969 · PRL 23 658 (1969) · do"⟩,
  ⟨801, "- BJORNBOE 1968 · NC B53 241 (1968) · do"⟩,
  ⟨802, "- BRIATORE 1968 · NC 57A 850 (1968) · do"⟩,
  ⟨803, "- FRANZINI 1968 · PRL 21 1013 (1968) · d"⟩,
  ⟨804, "- GARMIRE 1968 · PR 166 1280 (1968) · do"⟩,
  ⟨805, "- HANAYAMA 1968 · CJP 46 S734 (1968) · d"⟩,
  ⟨806, "- KASHA 1968 · PR 172 1297 (1968) · doi:"⟩,
  ⟨807, "- KASHA 1968B · PRL 20 217 (1968) · doi:"⟩,
  ⟨808, "- KASHA 1968C · CJP 46 S730 (1968) · doi"⟩,
  ⟨809, "- BARTON 1967 · PRSL 90 87 (1967) · doi:"⟩,
  ⟨810, "- BUHLER 1967 · NC 49A 209 (1967) · doi:"⟩,
  ⟨811, "- BUHLER 1967B · NC 51A 837 (1967) · doi"⟩
]

def s027Lines_2 : List TextLine := [
  ⟨812, "- GOMEZ 1967 · PRL 18 1022 (1967) · doi:"⟩,
  ⟨813, "- KASHA 1967 · PR 154 1263 (1967) · doi:"⟩,
  ⟨814, "- BARTON 1966 · PL 21 360 (1966) · doi:1"⟩,
  ⟨815, "- BUHLER 1966 · NC 45A 520 (1966) · doi:"⟩,
  ⟨816, "- KASHA 1966 · PR 150 1140 (1966) · doi:"⟩,
  ⟨817, "- LAMB 1966 · PRL 17 1068 (1966) · doi:1"⟩,
  ⟨818, "- DELISE 1965 · PR 140 B458 (1965) · doi"⟩,
  ⟨819, "- MASSAM 1965 · NC 40A 589 (1965) · doi:"⟩,
  ⟨820, "- BOWEN 1964 · PRL 13 728 (1964) · doi:1"⟩,
  ⟨821, "- SUNYAR 1964 · PR 136 B1157 (1964) · do"⟩,
  ⟨822, "  Note 1: ALEMANNO 2022 uses data from t"⟩,
  ⟨823, "  Note 2: See AGNESE 2015 Fig.6 for limi"⟩,
  ⟨824, "  Note 3: AMBROSIO 2000C limit is below "⟩,
  ⟨825, "  Note 4: Distribution in celestial sphe"⟩,
  ⟨826, "  Note 5: With telescope axis at zenith "⟩,
  ⟨827, "  Note 6: Leptonic quarks."⟩,
  ⟨828, "  Note 7: Lifetime >10**-8 s; charge +-0"⟩,
  ⟨829, "  Note 8: Time delayed air shower search"⟩,
  ⟨830, "  Note 9: Prompt air shower search."⟩,
  ⟨831, "  Note 10: Also e/4 and e/6 charges."⟩,
  ⟨832, "  Note 11: No events in subsequent exper"⟩,
  ⟨833, ""⟩,
  ⟨834, "#### S027RHO · Quark Density -- Matter S"⟩,
  ⟨835, "Summary value, 2026 edition: none given "⟩,
  ⟨836, "Measurements in the listing: 50. A = use"⟩,
  ⟨837, "- LEE 2002 · PR D66 012002 (2002) · doi:"⟩,
  ⟨838, "- HALYO 2000 · PRL 84 2576 (2000) · doi:"⟩,
  ⟨839, "- MAR 1996 · PR D53 6017 (1996) · doi:10"⟩,
  ⟨840, "- PERERA 1993 · PRL 70 1053 (1993) · doi"⟩,
  ⟨841, "- HOMER 1992 · ZPHY C55 549 (1992) · doi"⟩,
  ⟨842, "- JONES 1989 · ZPHY C43 349 (1989) · doi"⟩,
  ⟨843, "- MILNER 1987 · PR D36 37 (1987) · doi:1"⟩,
  ⟨844, "- SMITH 1987 · PL B197 447 (1987) · doi:"⟩,
  ⟨845, "- VANPOLEN 1987 · PR D36 1983 (1987) · d"⟩,
  ⟨846, "- VANPOLEN 1987 · PR D36 1983 (1987) · d"⟩,
  ⟨847, "- SAVAGE 1986 · PL 167B 481 (1986) · doi"⟩,
  ⟨848, "- SMITH 1986 · PL B171 129 (1986) · doi:"⟩,
  ⟨849, "- SMITH 1986B · PL B181 407 (1986) · doi"⟩,
  ⟨850, "- MILNER 1985 · PRL 54 1472 (1985) · doi"⟩,
  ⟨851, "- SMITH 1985 · PL 153B 188 (1985) · doi:"⟩,
  ⟨852, "- KUTSCHERA 1984 · PR D29 791 (1984) · d"⟩,
  ⟨853, "- MARINELLI 1984 · PL 137B 439 (1984) · "⟩,
  ⟨854, "- JOYCE 1983 · PRL 51 731 (1983) · doi:1"⟩,
  ⟨855, "- LIEBOWITZ 1983 · PRL 50 1640 (1983) · "⟩,
  ⟨856, "- VANDESTEEG 1983 · PRL 50 1234 (1983) ·"⟩,
  ⟨857, "- HODGES 1981 · PRL 47 1651 (1981) · doi"⟩,
  ⟨858, "- LARUE 1981 · PRL 46 967 (1981) · doi:1"⟩,
  ⟨859, "- LARUE 1981 · PRL 46 967 (1981) · doi:1"⟩,
  ⟨860, "- MARINELLI 1980B · PL 94B 433 (1980) · "⟩,
  ⟨861, "- BOYD 1979 · PRL 43 1288 (1979) · doi:1"⟩,
  ⟨862, "- LARUE 1979 · PRL 42 142 (1979) · doi:1"⟩,
  ⟨863, "- OGORODNIKOV 1979 · JETP 49 953 (1979) "⟩,
  ⟨864, "- BOYD 1978 · PRL 40 216 (1978) · doi:10"⟩,
  ⟨865, "- BOYD 1978B · PL 72B 484 (1978) · doi:1"⟩,
  ⟨866, "- LUND 1978 · RA 25 75 (1978) · doi:10.1"⟩,
  ⟨867, "- PUTT 1978 · PR D17 1466 (1978) · doi:1"⟩,
  ⟨868, "- SCHIFFER 1978 · PR D17 2241 (1978) · d"⟩,
  ⟨869, "- BLAND 1977 · PRL 39 369 (1977) · doi:1"⟩,
  ⟨870, "- GALLINARO 1977 · PRL 38 1255 (1977) · "⟩,
  ⟨871, "- LARUE 1977 · PRL 38 1011 (1977) · doi:"⟩,
  ⟨872, "- LARUE 1977 · PRL 38 1011 (1977) · doi:"⟩,
  ⟨873, "- MULLER 1977 · SCI 196 521 (1977) · doi"⟩,
  ⟨874, "- OGORODNIKOV 1977 · JETP 45 857 (1977) "⟩,
  ⟨875, "- STEVENS 1976 · PR D14 716 (1976) · doi"⟩,
  ⟨876, "- ELBERT 1970 · NP B20 217 (1970) · doi:"⟩,
  ⟨877, "- MORPURGO 1970 · NIM 79 95 (1970) · doi"⟩,
  ⟨878, "- COOK 1969 · PR 188 2092 (1969) · doi:1"⟩,
  ⟨879, "- BRAGINSK 1968 · JETP 27 51 (1968) · do"⟩,
  ⟨880, "- RANK 1968 · PR 176 1635 (1968) · doi:1"⟩,
  ⟨881, "- STOVER 1967 · PR 164 1599 (1967) · doi"⟩,
  ⟨882, "- BENNETT 1966 · PRL 17 1196 (1966) · do"⟩,
  ⟨883, "- CHUPKA 1966 · PRL 17 60 (1966) · doi:1"⟩,
  ⟨884, "- GALLINARO 1966 · PL 23 609 (1966) · do"⟩,
  ⟨885, "- HILLAS 1959 · NAT 184 B92 (1959) · doi"⟩,
  ⟨886, "- MILLIKAN 1910 · Phil Mag 19 209 (1910)"⟩,
  ⟨887, "  Note 1: 95% CL limit for fractional ch"⟩,
  ⟨888, "  Note 2: 95% CL limit for particles wit"⟩,
  ⟨889, "  Note 3: Also set limits for Q = +-e/6."⟩,
  ⟨890, "  Note 4: Note that in PHILLIPS 1988 the"⟩,
  ⟨891, "  Note 5: Limit inferred by JONES 1977B."⟩,
  ⟨892, ""⟩,
  ⟨893, "## S028 · Magnetic Monopole Searches"⟩
]

def s027Lines : List TextLine := s027Lines_0 ++ s027Lines_1 ++ s027Lines_2

def rPoints : ℕ := points.length
def series : ℕ := seriesNames.length
def exclsum : ℕ := (points.filter (fun p => p.series == "EXCLSUM 19")).length
def peaks : ℕ := peakPoints.length
def s009t : ℕ := (blockCount "#### S009T " "#" s009tLines).getD 0
def s027 : List ℕ := subCounts "#### S027" (blockInside s027Lines)

set_option maxRecDepth 100000 in
theorem points_parse : points.all (fun p => fivePlaces p.tok == some p.ecm && fivePlaces p.rtok == some p.r) = true := by
  decide +kernel

end Pilot.Instance.ColourCensus

set_option maxRecDepth 100000 in
/-- **Closure** of `colour_census_goal`: the colour program's counts, computed here from the kept lines: 1,400 points, 45 series, 876 `EXCLSUM 19` points, 16 peak points, 9 S009T lines, the 218 S027 lines split `29+8+70+61+50` (C183, C220, C252, C299, C674-675). -/
theorem Pilot.Closed.colour_census_goal_closed :
    Patterns.Finite.Targets.colour_census_goal Pilot.Instance.ColourCensus.rPoints Pilot.Instance.ColourCensus.series Pilot.Instance.ColourCensus.exclsum Pilot.Instance.ColourCensus.peaks Pilot.Instance.ColourCensus.s009t Pilot.Instance.ColourCensus.s027 := by
  unfold Patterns.Finite.Targets.colour_census_goal
  decide +kernel

set_option maxRecDepth 100000 in
/-- The 16 peak points lie exactly in the six series named at C220, and their `R` runs from `3455.58` to `3540.10` (printed `3455.6–3540.1`). -/
theorem Pilot.MF.Check.colour_peak_points :
    (Pilot.Instance.ColourCensus.peakPoints.map (·.series)).dedup.length = 6 ∧
    ["ABREU 94", "ABREU 94G", "ACCIARRI 94", "ACTON 93C", "ALEXANDER 91C", "BUSKULIC 93"].all (fun n => (Pilot.Instance.ColourCensus.peakPoints.map (·.series)).contains n) = true ∧
    Pilot.Instance.ColourCensus.peakPoints.all (fun p => ["ABREU 94", "ABREU 94G", "ACCIARRI 94", "ACTON 93C", "ALEXANDER 91C", "BUSKULIC 93"].contains p.series) = true ∧
    Pilot.Instance.ColourCensus.peakPoints.all (fun p => decide (345558000 ≤ p.r) && decide (p.r ≤ 354010000)) = true ∧
    Pilot.Instance.ColourCensus.peakPoints.any (fun p => p.r == 345558000) = true ∧ Pilot.Instance.ColourCensus.peakPoints.any (fun p => p.r == 354010000) = true := by
  decide +kernel

/-- The header cells of the two catalogues (`particles_summary.md` line 7, `all_particles_2026.md` line 7), verbatim. -/
def Pilot.Instance.ColourCensus.headers : List String := ["Name in the documents", "Entry", "Listing name", "MC number", "Charge", "I", "G", "J", "P", "C", "P/A/S", "Roster key", "Rest energy", "Width or mean life", "Entry", "Listing name", "MC number", "Charge", "I", "G", "J", "P", "C", "P/A/S", "Rest energy", "Width or mean life"]
/-- The frozen rows of entries S024 and B033 (the colour program's `@tag`): (line, Entry, J), verbatim. -/
def Pilot.Instance.ColourCensus.tagRows : List (ℕ × String × String) := [(56, "S024", "3/2"), (57, "S024", "3/2"), (58, "B033", "3/2"), (59, "B033", "3/2"), (60, "B033", "3/2"), (61, "B033", "3/2"), (62, "B033", "3/2"), (63, "B033", "3/2"), (64, "B033", "3/2"), (65, "B033", "3/2")]

/-- V.C (C39-312, C673-675): the data schema has no colour column (the program's `die "Inspect new colour column"` on `/colou?r|^[RJ]_C$/i`), so zero independently read `J_C` values; and the ten `Δ, Ω` rows (S024, B033) print `j = 3/2`. -/
theorem Pilot.MF.Check.colour_schema :
    Pilot.Instance.ColourCensus.headers.all (fun h =>
      let l := h.toList.map Char.toLower
      !(Pilot.MF.Data.containsL "colour".toList l || Pilot.MF.Data.containsL "color".toList l ||
        l = "r_c".toList || l = "j_c".toList)) = true ∧
    Pilot.Instance.ColourCensus.tagRows.length = 10 ∧
    Pilot.Instance.ColourCensus.tagRows.all (fun x => x.2.2 == "3/2") = true := by
  decide +kernel

/-! ## `colour_comparison_values_goal` (C.COMP, C214 (contract C181-312, C673-682))

Source: work/III-pat-col.md line 214 ('BAI 01 at 2.600 GeV gives R=2.380+-0.060 statistical with 6.30% in the point-systematic column. The inverse gives 3.570+-0.090 statistical and 0.225 from that systematic term'); companion values lines 216, 220, 275. Evidence: `evidence/III-pat/R_ratio_compilation.dat` line 941. Label: IMPORT (the compiled R is 'IMPORT as reductions', C183; the light sum 2/3 and N_c R comparison formula are COMP IMPORT, C214). -/

namespace Pilot.Instance.ColourComparison
open Pilot.MF.Data

/-- The `BAI 01` point at E(cm) `2.60000` GeV, `evidence/III-pat/R_ratio_compilation.dat` line 941, verbatim. -/
def pointLine : TextLine := ⟨941, "   2.60000     2.60000    2.60000     2.38000    +0.06000   -0.06000     0.00000  'BAI 01         ' 'HEPEX-0102003  '   +6.30  -6.30 '                                                                                                                                    '"⟩
/-- Its tokens: E(cm), R, +stat, -stat (columns 1, 4, 5, 6) and the point-systematic +, - in percent (the two fields after the second quoted field). -/
def tokens : List String := ["2.60000", "2.38000", "+0.06000", "-0.06000", "+6.30", "-6.30"]
def R : ℚ := decQ (238000, 5)
def dRstat : ℚ := decQ (6000, 5)
/-- The systematic term in `R` units: `R × (sys(ptp,%%)) / 100` (C214: '6.30%% in the point-systematic column'). -/
def dRsys : ℚ := R * decQ (630, 2) / 100

theorem tokens_parse :
    (tokens.map (fun t => parseDec (String.ofList (t.toList.filter (· != '+'))))) =
      [some (260000, 5), some (238000, 5), some (6000, 5), some (-6000, 5), some (630, 2), some (-630, 2)] := by decide +kernel

theorem tokens_in_line : tokens.all (fun t => (pointLine.text.toList.splitOn ' ').contains t.toList) = true := by
  decide +kernel

end Pilot.Instance.ColourComparison

/-- **Closure** of `colour_comparison_values_goal` on the compiled point (IMPORT as a reduction; the inverse `N_eff = 3R/2` is the comparison formula, COMP IMPORT): `3.570`, `0.090`, `0.225` (C214). -/
theorem Pilot.Closed.colour_comparison_values_goal_closed :
    Patterns.Finite.Targets.colour_comparison_values_goal Pilot.Instance.ColourComparison.R Pilot.Instance.ColourComparison.dRstat Pilot.Instance.ColourComparison.dRsys := by
  unfold Patterns.Finite.Targets.colour_comparison_values_goal
  simp only [Pilot.Instance.ColourComparison.R, Pilot.Instance.ColourComparison.dRstat, Pilot.Instance.ColourComparison.dRsys, Pilot.MF.Data.decQ]
  norm_num [abs_lt]

namespace Pilot.Instance.ColourComparison
open Pilot.MF.Data

/-- S044R9, `evidence/III-pat/decays_bosons.md` line 62, verbatim value field: `G(Z --> hadrons)/G(Z --> mu+ mu-)` (evaluated, IMPORT, FC). -/
def widthRatio_text : String := "20.785+-0.033"
def widthRatio : ℚ := decQ (20785, 3)
theorem widthRatio_parses : (parsePM widthRatio_text).map (·.1) = some (20785, 3) := by decide +kernel

/-- S009.1, `evidence/III-pat/decays_mesons.md` line 51, verbatim value field `(98.823+-0.034)E-2` (evaluated, IMPORT, FC); the share is the mantissa times `10^-2`. -/
def branching : ℚ := decQ (98823, 3) / 100
/-- LARIN 2020's `Gamma(pi0 --> gamma gamma)` in eV, `evidence/III-pat/properties_mesons.md` line 174 (note 1 of S009T). -/
def width : ℚ := decQ (7802, 3)
/-- The document's unit conversion `6.58212e-16` eV s (C275; IMPORT as a unit definition). -/
def hbarEVs : ℚ := 658212 / 10 ^ 21

end Pilot.Instance.ColourComparison

/-- C220: the peak points lie `166` to `170` times the width ratio `20.785` (to the nearest integer, from `3455.58/20.785 = 166.25…` to `3540.10/20.785 = 170.32…`). -/
theorem Pilot.MF.Check.colour_peak_over_width :
    (165.5 : ℚ) < (345558000 / 10^5 : ℚ) / Pilot.Instance.ColourComparison.widthRatio ∧ (354010000 / 10^5 : ℚ) / Pilot.Instance.ColourComparison.widthRatio < 170.5 := by
  simp only [Pilot.Instance.ColourComparison.widthRatio, Pilot.MF.Data.decQ]
  norm_num

/-- C275: `ħ b/Γ = 8.33716·10⁻¹⁷` s at the printed centres (strict bracket at the printed place). -/
theorem Pilot.MF.Check.colour_pion_lifetime :
    |Pilot.Instance.ColourComparison.hbarEVs * Pilot.Instance.ColourComparison.branching / Pilot.Instance.ColourComparison.width - 833716 / 10^22| < 5 / 10^23 := by
  simp only [Pilot.Instance.ColourComparison.hbarEVs, Pilot.Instance.ColourComparison.branching, Pilot.Instance.ColourComparison.width, Pilot.MF.Data.decQ]
  norm_num [abs_lt]

/-! ## The roster (shared by `roster_name_spin_goal` and `bottom_share_family_goal`)

Source: the `const data` block of `work/III-search.md`, lines 373-399 (27 lines = keys H01-H27 in order, work/III-hadrons.md lines 26-52; 41 names). AS-P11 signed assignments, UNTRACED / IMPORT at source. -/

namespace Pilot.Instance.Roster
open Pilot.MF.Data

/-- A roster name: name, charge, vector `(2I₃, B, S, C, B')`, roster line (key `H<line>`), source line. -/
structure Name where
  name : String
  q : ℤ
  r : List ℤ
  group : ℕ
  srcLine : ℕ
  deriving DecidableEq

def names : List Name := [
  ⟨"p", 1, [1, 1, 0, 0, 0], 1, 373⟩,
  ⟨"n", 0, [-1, 1, 0, 0, 0], 1, 373⟩,
  ⟨"Lambda0", 0, [0, 1, -1, 0, 0], 2, 374⟩,
  ⟨"Sigma+", 1, [2, 1, -1, 0, 0], 3, 375⟩,
  ⟨"Sigma0", 0, [0, 1, -1, 0, 0], 3, 375⟩,
  ⟨"Sigma-", -1, [-2, 1, -1, 0, 0], 3, 375⟩,
  ⟨"Xi0", 0, [1, 1, -2, 0, 0], 4, 376⟩,
  ⟨"Xi-", -1, [-1, 1, -2, 0, 0], 4, 376⟩,
  ⟨"Omega-", -1, [0, 1, -3, 0, 0], 5, 377⟩,
  ⟨"Delta++", 2, [3, 1, 0, 0, 0], 6, 378⟩,
  ⟨"Delta+", 1, [1, 1, 0, 0, 0], 6, 378⟩,
  ⟨"Delta0", 0, [-1, 1, 0, 0, 0], 6, 378⟩,
  ⟨"Delta-", -1, [-3, 1, 0, 0, 0], 6, 378⟩,
  ⟨"Lambda_c+", 1, [0, 1, 0, 1, 0], 7, 379⟩,
  ⟨"Sigma_c++", 2, [2, 1, 0, 1, 0], 8, 380⟩,
  ⟨"Xi_c0", 0, [-1, 1, -1, 1, 0], 9, 381⟩,
  ⟨"Omega_c0", 0, [0, 1, -2, 1, 0], 10, 382⟩,
  ⟨"Xi_cc++", 2, [1, 1, 0, 2, 0], 11, 383⟩,
  ⟨"Lambda_b0", 0, [0, 1, 0, 0, -1], 12, 384⟩,
  ⟨"Sigma_b-", -1, [-2, 1, 0, 0, -1], 13, 385⟩,
  ⟨"pbar", -1, [-1, -1, 0, 0, 0], 14, 386⟩,
  ⟨"pi+", 1, [2, 0, 0, 0, 0], 15, 387⟩,
  ⟨"pi0", 0, [0, 0, 0, 0, 0], 15, 387⟩,
  ⟨"pi-", -1, [-2, 0, 0, 0, 0], 15, 387⟩,
  ⟨"K+", 1, [1, 0, 1, 0, 0], 16, 388⟩,
  ⟨"K0", 0, [-1, 0, 1, 0, 0], 16, 388⟩,
  ⟨"K-", -1, [-1, 0, -1, 0, 0], 17, 389⟩,
  ⟨"K0bar", 0, [1, 0, -1, 0, 0], 17, 389⟩,
  ⟨"eta", 0, [0, 0, 0, 0, 0], 18, 390⟩,
  ⟨"D+", 1, [1, 0, 0, 1, 0], 19, 391⟩,
  ⟨"D0", 0, [-1, 0, 0, 1, 0], 19, 391⟩,
  ⟨"Ds+", 1, [0, 0, 1, 1, 0], 20, 392⟩,
  ⟨"B+", 1, [1, 0, 0, 0, 1], 21, 393⟩,
  ⟨"B0", 0, [-1, 0, 0, 0, 1], 21, 393⟩,
  ⟨"Bs0", 0, [0, 0, -1, 0, 1], 22, 394⟩,
  ⟨"Bc+", 1, [0, 0, 0, 1, 1], 23, 395⟩,
  ⟨"J/psi", 0, [0, 0, 0, 0, 0], 24, 396⟩,
  ⟨"Upsilon(1S)", 0, [0, 0, 0, 0, 0], 24, 396⟩,
  ⟨"Pc4312+", 1, [1, 1, 0, 0, 0], 25, 397⟩,
  ⟨"Zc3900+", 1, [2, 0, 0, 0, 0], 26, 398⟩,
  ⟨"Tcc+", 1, [0, 0, 0, 2, 0], 27, 399⟩
]

/-- The frozen rows (`evidence/III-pat/particles_summary.md` lines 9-118): row, line, Listing name, Charge, J, Roster key, verbatim. -/
structure KeyRow where
  r : ℕ
  line : ℕ
  name : String
  charge : String
  j : String
  key : String
  deriving DecidableEq

def keyRows : List KeyRow := [
  ⟨1, 9, "e-", "-1", "1/2", ""⟩,
  ⟨2, 10, "e+", "+1", "1/2", ""⟩,
  ⟨3, 11, "mu-", "-1", "1/2", ""⟩,
  ⟨4, 12, "mu+", "+1", "1/2", ""⟩,
  ⟨5, 13, "tau-", "-1", "1/2", ""⟩,
  ⟨6, 14, "tau+", "+1", "1/2", ""⟩,
  ⟨7, 15, "nu_e", "0", "1/2", ""⟩,
  ⟨8, 16, "nubar_e", "0", "1/2", ""⟩,
  ⟨9, 17, "nu_mu", "0", "1/2", ""⟩,
  ⟨10, 18, "nubar_mu", "0", "1/2", ""⟩,
  ⟨11, 19, "nu_tau", "0", "1/2", ""⟩,
  ⟨12, 20, "nubar_tau", "0", "1/2", ""⟩,
  ⟨13, 21, "d", "-1/3", "1/2", ""⟩,
  ⟨14, 22, "dbar", "+1/3", "1/2", ""⟩,
  ⟨15, 23, "u", "+2/3", "1/2", ""⟩,
  ⟨16, 24, "ubar", "-2/3", "1/2", ""⟩,
  ⟨17, 25, "s", "-1/3", "1/2", ""⟩,
  ⟨18, 26, "sbar", "+1/3", "1/2", ""⟩,
  ⟨19, 27, "c", "+2/3", "1/2", ""⟩,
  ⟨20, 28, "cbar", "-2/3", "1/2", ""⟩,
  ⟨21, 29, "b", "-1/3", "1/2", ""⟩,
  ⟨22, 30, "bbar", "+1/3", "1/2", ""⟩,
  ⟨23, 31, "t", "+2/3", "1/2", ""⟩,
  ⟨24, 32, "tbar", "-2/3", "1/2", ""⟩,
  ⟨25, 33, "(no particle row: a joint entry)", "", "", ""⟩,
  ⟨26, 34, "gamma", "0", "1", ""⟩,
  ⟨27, 35, "g", "0", "1", ""⟩,
  ⟨28, 36, "W+", "+1", "1", ""⟩,
  ⟨29, 37, "W-", "-1", "1", ""⟩,
  ⟨30, 38, "Z0", "0", "1", ""⟩,
  ⟨31, 39, "H", "0", "0", ""⟩,
  ⟨32, 40, "p", "+1", "1/2", "H01, H14"⟩,
  ⟨33, 41, "pbar", "-1", "1/2", "H01, H14"⟩,
  ⟨34, 42, "n", "0", "1/2", "H01"⟩,
  ⟨35, 43, "nbar", "0", "1/2", "H01"⟩,
  ⟨36, 44, "Lambda0", "0", "1/2", "H02"⟩,
  ⟨37, 45, "Lambdabar0", "0", "1/2", "H02"⟩,
  ⟨38, 46, "Sigma+", "+1", "1/2", "H03"⟩,
  ⟨39, 47, "Sigmabar-", "-1", "1/2", "H03"⟩,
  ⟨40, 48, "Sigma0", "0", "1/2", "H03"⟩,
  ⟨41, 49, "Sigmabar0", "0", "1/2", "H03"⟩,
  ⟨42, 50, "Sigma-", "-1", "1/2", "H03"⟩,
  ⟨43, 51, "Sigmabar+", "+1", "1/2", "H03"⟩,
  ⟨44, 52, "Xi0", "0", "1/2", "H04"⟩,
  ⟨45, 53, "Xibar0", "0", "1/2", "H04"⟩,
  ⟨46, 54, "Xi-", "-1", "1/2", "H04"⟩,
  ⟨47, 55, "Xibar+", "+1", "1/2", "H04"⟩,
  ⟨48, 56, "Omega-", "-1", "3/2", "H05"⟩,
  ⟨49, 57, "Omegabar+", "+1", "3/2", "H05"⟩,
  ⟨50, 58, "Delta(1232)-", "-1", "3/2", "H06"⟩,
  ⟨51, 59, "Deltabar(1232)+", "+1", "3/2", "H06"⟩,
  ⟨52, 60, "Delta(1232)0", "0", "3/2", "H06"⟩,
  ⟨53, 61, "Deltabar(1232)0", "0", "3/2", "H06"⟩,
  ⟨54, 62, "Delta(1232)+", "+1", "3/2", "H06"⟩,
  ⟨55, 63, "Deltabar(1232)-", "-1", "3/2", "H06"⟩,
  ⟨56, 64, "Delta(1232)++", "+2", "3/2", "H06"⟩,
  ⟨57, 65, "Deltabar(1232)--", "-2", "3/2", "H06"⟩,
  ⟨58, 66, "Lambda_c()+", "+1", "1/2", "H07"⟩,
  ⟨59, 67, "Lambdabar_c()-", "-1", "1/2", "H07"⟩,
  ⟨60, 68, "Sigma_c(2455)0", "0", "1/2", "H08"⟩,
  ⟨61, 69, "Sigmabar_c(2455)0", "0", "1/2", "H08"⟩,
  ⟨62, 70, "Sigma_c(2455)+", "+1", "1/2", "H08"⟩,
  ⟨63, 71, "Sigmabar_c(2455)-", "-1", "1/2", "H08"⟩,
  ⟨64, 72, "Sigma_c(2455)++", "+2", "1/2", "H08"⟩,
  ⟨65, 73, "Sigmabar_c(2455)--", "-2", "1/2", "H08"⟩,
  ⟨66, 74, "Xi_c()0", "0", "1/2", "H09"⟩,
  ⟨67, 75, "Xibar_c()0", "0", "1/2", "H09"⟩,
  ⟨68, 76, "Omega_c()0", "0", "1/2", "H10"⟩,
  ⟨69, 77, "Omegabar_c()0", "0", "1/2", "H10"⟩,
  ⟨70, 78, "Xi_cc()++", "+2", "?", "H11"⟩,
  ⟨71, 79, "Xi_cc()--", "-2", "?", "H11"⟩,
  ⟨72, 80, "Lambda_b()0", "0", "1/2", "H12"⟩,
  ⟨73, 81, "Lambdabar_b()0", "0", "1/2", "H12"⟩,
  ⟨74, 82, "Sigma_b()-", "-1", "1/2", "H13"⟩,
  ⟨75, 83, "Sigmabar_b()+", "+1", "1/2", "H13"⟩,
  ⟨76, 84, "Sigma_b()0", "0", "1/2", "H13"⟩,
  ⟨77, 85, "Sigmabar_b()0", "0", "1/2", "H13"⟩,
  ⟨78, 86, "Sigma_b()+", "+1", "1/2", "H13"⟩,
  ⟨79, 87, "Sigmabar_b()-", "-1", "1/2", "H13"⟩,
  ⟨80, 88, "pi+", "+1", "0", "H15"⟩,
  ⟨81, 89, "pi-", "-1", "0", "H15"⟩,
  ⟨82, 90, "pi0", "0", "0", "H15"⟩,
  ⟨83, 91, "K+", "+1", "0", "H16, H17"⟩,
  ⟨84, 92, "K-", "-1", "0", "H16, H17"⟩,
  ⟨85, 93, "K0", "0", "0", "H16, H17"⟩,
  ⟨86, 94, "Kbar0", "0", "0", "H16, H17"⟩,
  ⟨87, 95, "K(S)0", "0", "0", "H16, H17"⟩,
  ⟨88, 96, "K(L)0", "0", "0", "H16, H17"⟩,
  ⟨89, 97, "eta", "0", "0", "H18"⟩,
  ⟨90, 98, "D+", "+1", "0", "H19"⟩,
  ⟨91, 99, "D-", "-1", "0", "H19"⟩,
  ⟨92, 100, "D0", "0", "0", "H19"⟩,
  ⟨93, 101, "Dbar0", "0", "0", "H19"⟩,
  ⟨94, 102, "D_s()+", "+1", "0", "H20"⟩,
  ⟨95, 103, "D_s()-", "-1", "0", "H20"⟩,
  ⟨96, 104, "B+", "+1", "0", "H21"⟩,
  ⟨97, 105, "B-", "-1", "0", "H21"⟩,
  ⟨98, 106, "B0", "0", "0", "H21"⟩,
  ⟨99, 107, "Bbar0", "0", "0", "H21"⟩,
  ⟨100, 108, "B_s()0", "0", "0", "H22"⟩,
  ⟨101, 109, "Bbar_s()0", "0", "0", "H22"⟩,
  ⟨102, 110, "B_c()+", "+1", "0", "H23"⟩,
  ⟨103, 111, "B_c()-", "-1", "0", "H23"⟩,
  ⟨104, 112, "J/psi(1S)", "0", "1", "H24"⟩,
  ⟨105, 113, "Upsilon(1S)", "0", "1", "H24"⟩,
  ⟨106, 114, "P_c_cbar(4312)+", "+1", "?", "H25"⟩,
  ⟨107, 115, "T_c_cbar_1(3900)+", "+1", "1", "H26"⟩,
  ⟨108, 116, "T_c_c(3875)+", "+1", "?", "H27"⟩,
  ⟨109, 117, "Xi_cc()+", "+1", "?", ""⟩,
  ⟨110, 118, "Xibar_cc()-", "-1", "?", ""⟩
]

/-- The generated roster is the one agent A's certified `Roster.roster` holds (same names, charges, vectors, lines). -/
theorem agrees_with_certified :
    names.map (fun e => (e.name, e.q, e.r, e.group)) =
      Patterns.Finite.Roster.roster.map (fun e => (e.name, e.q, e.r, e.group)) := by
  decide +kernel

/-- The frozen rows a roster name identifies: its key and its charge. -/
def rowsFor (n : Name) : List KeyRow :=
  keyRows.filter (fun x => (keyGroups x.key).contains n.group && thirds x.charge == some (3 * n.q))

/-- The name-level spin map: the common `J` cell of the rows a name identifies. -/
def spinOf (s : String) : String :=
  match names.find? (fun n => n.name == s) with
  | none => "not a roster name"
  | some n => match ((rowsFor n).map (·.j)).dedup with
    | [j] => j
    | [] => "no frozen row"
    | _ => "conflicting rows"

def nameList : List String := names.map (·.name)

end Pilot.Instance.Roster

/-- **Closure** of `roster_name_spin_goal` (T224): the 41 names have 15 zero, 15 half, three unit, five three-half and three undetermined spin labels, on the listing's J cells (IMPORT) and the AS-P11 roster. -/
theorem Pilot.Closed.roster_name_spin_goal_closed :
    Patterns.Finite.Targets.roster_name_spin_goal Pilot.Instance.Roster.spinOf Pilot.Instance.Roster.nameList := by
  unfold Patterns.Finite.Targets.roster_name_spin_goal
  decide +kernel

/-- The map is total and consistent: every name identifies at least one frozen row and all its rows carry one J cell; the three undetermined names are `Xi_cc++`, `Pc4312+`, `Tcc+`, each `?`. -/
theorem Pilot.MF.Check.roster_spin_map :
    Pilot.Instance.Roster.names.all (fun n => !(Pilot.Instance.Roster.rowsFor n).isEmpty && ((Pilot.Instance.Roster.rowsFor n).map (·.j)).dedup.length == 1) = true ∧
    Pilot.Instance.Roster.nameList.filter (fun s => !(Pilot.Instance.Roster.spinOf s ∈ ["0", "1/2", "1", "3/2"])) = ["Xi_cc++", "Pc4312+", "Tcc+"] ∧
    ["Xi_cc++", "Pc4312+", "Tcc+"].map Pilot.Instance.Roster.spinOf = ["?", "?", "?"] := by
  decide +kernel

/-! ## `bottom_share_family_goal` (Q.DELTA, Q350)

Source: work/III-pat-q.md line 350 ('III-bottom independently gives a family 0<rho<1 with the same 41 total charges and different fifth-mode shares'); work/III-bottom.md lines 111-120 (the family (1) and 'Summing gives sum j_n = sum r_n/2 = Q on the BN table'). Family: j1 = r1/2 + (1/2 - rho)(r2 + r5), j2 = rho r2, j3 = r3/2, j4 = r4/2, j5 = rho r5, r = (2I3, B, S, C, B') (III-bottom.md lines 112-118). Label: the family is a construction (mathematics) on the AS-P11 classified vectors (UNTRACED / IMPORT at source); the electric premises Q0, Qadd at their labels for the physical reading. -/

namespace Pilot.Instance.BottomFamily
open Pilot.MF.Data

/-- The family (1) of `work/III-bottom.md` lines 112-118 on `r = (2I₃, B, S, C, B')`:
`j₁ = r₁/2 + (1/2 - ρ)(r₂ + r₅)`, `j₂ = ρ r₂`, `j₃ = r₃/2`, `j₄ = r₄/2`, `j₅ = ρ r₅`. -/
noncomputable def j (ρ : ℝ) (r : List ℤ) : List ℝ :=
  [(r.getD 0 0 : ℝ) / 2 + (1/2 - ρ) * ((r.getD 1 0 : ℝ) + (r.getD 4 0 : ℝ)), ρ * (r.getD 1 0 : ℝ),
   (r.getD 2 0 : ℝ) / 2, (r.getD 3 0 : ℝ) / 2, ρ * (r.getD 4 0 : ℝ)]

/-- The rational number whose cast is `x` (0 if there is none). -/
noncomputable def ratOf (x : ℝ) : ℚ := Classical.epsilon (fun q : ℚ => (q : ℝ) = x)

theorem ratOf_cast (q : ℚ) : ratOf (q : ℝ) = q := by
  have h : ((ratOf (q : ℝ) : ℚ) : ℝ) = (q : ℝ) :=
    Classical.epsilon_spec (p := fun p : ℚ => (p : ℝ) = (q : ℝ)) ⟨q, rfl⟩
  exact_mod_cast h

/-- The 41 total charges of the family at `ρ`: for each roster name, the rational value of `j₁ + … + j₅`. -/
noncomputable def totals (ρ : ℝ) : List ℚ := Pilot.Instance.Roster.names.map (fun e => ratOf (j ρ e.r).sum)

/-- The 41 fifth-mode shares `j₅` at `ρ`. -/
noncomputable def fifth (ρ : ℝ) : List ℝ := Pilot.Instance.Roster.names.map (fun e => (j ρ e.r).getD 4 0)

theorem j_sum (ρ : ℝ) (r : List ℤ) :
    (j ρ r).sum = (((r.getD 0 0 + r.getD 1 0 + r.getD 2 0 + r.getD 3 0 + r.getD 4 0 : ℤ) : ℚ) / 2 : ℚ) := by
  simp only [j, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- For every `ρ` the totals are the half component sums; they do not depend on `ρ`. -/
theorem totals_eq (ρ : ℝ) :
    totals ρ = Pilot.Instance.Roster.names.map (fun e => (((e.r.getD 0 0 + e.r.getD 1 0 + e.r.getD 2 0 + e.r.getD 3 0 + e.r.getD 4 0 : ℤ) : ℚ) / 2)) := by
  unfold totals
  refine List.map_congr_left (fun e _ => ?_)
  rw [j_sum]
  exact_mod_cast ratOf_cast _

theorem fifth_eq (ρ : ℝ) : fifth ρ = Pilot.Instance.Roster.names.map (fun e => ρ * (e.r.getD 4 0 : ℝ)) := by
  unfold fifth
  refine List.map_congr_left (fun e _ => ?_)
  simp [j]

theorem fifth_column_sum : ((Pilot.Instance.Roster.names.map (fun e => e.r.getD 4 0)).sum : ℤ) = 2 := by decide +kernel

theorem fifth_sum (ρ : ℝ) : (fifth ρ).sum = 2 * ρ := by
  rw [fifth_eq, List.sum_map_mul_left]
  have h := congrArg (fun z : ℤ => (z : ℝ)) fifth_column_sum
  simp only [Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_ofNat] at h
  rw [h]; ring

end Pilot.Instance.BottomFamily

/-- **Closure** of `bottom_share_family_goal` (Q350): for any two shares `0 < ρ₁ ≠ ρ₂ < 1` the family gives the same 41 totals and different fifth-mode shares. Mathematics of the construction on the AS-P11 vectors; no physical identification of a mode. -/
theorem Pilot.Closed.bottom_share_family_goal_closed :
    Patterns.Finite.Targets.bottom_share_family_goal Pilot.Instance.BottomFamily.totals Pilot.Instance.BottomFamily.fifth := by
  intro ρ₁ ρ₂ _ _ _ _ hne
  refine ⟨by rw [Pilot.Instance.BottomFamily.totals_eq, Pilot.Instance.BottomFamily.totals_eq], fun h => hne ?_⟩
  have := congrArg List.sum h
  rw [Pilot.Instance.BottomFamily.fifth_sum, Pilot.Instance.BottomFamily.fifth_sum] at this
  linarith

/-- The totals are the listed charges of the 41 names (on the roster, `2Q = Σ r`), for every `ρ`. -/
theorem Pilot.MF.Check.bottom_totals_are_charges (ρ : ℝ) :
    Pilot.Instance.BottomFamily.totals ρ = Pilot.Instance.Roster.names.map (fun e => (e.q : ℚ)) := by
  rw [Pilot.Instance.BottomFamily.totals_eq]
  have h : Pilot.Instance.Roster.names.all (fun e => e.r.getD 0 0 + e.r.getD 1 0 + e.r.getD 2 0 + e.r.getD 3 0 + e.r.getD 4 0 == 2 * e.q) = true := by
    decide +kernel
  rw [List.all_eq_true] at h
  refine List.map_congr_left (fun e he => ?_)
  have h2 := h e he
  simp only [beq_iff_eq] at h2
  rw [h2]
  push_cast
  ring

/-! ## `row_join_goal` (Q.ROW.r, C.ROW.r, F.ROW.r, S.ROW.r, I.ROW.r, G.ROW.r, E.ROW.r, T.ROW.r.s (contract B3, D1 row_join))

Source: contract B3 'Frozen row expansion': target row r at Q(71+r), C(53+r), F(55+r), S(48+r), I(56+r), G(47+r), E(56+r), T(53+r); 'Compare the literal listing fields to A.12 line 8+r'. Label: the listing fields are IMPORT (PDG assignments and evaluations, contract B2 DATA); the comparison is a transcription check (readiness A).

Covered: the literal listing fields of the eight row tables (row or line number, entry, charge, spin, energy reference and concise value) by the column rules below. Not covered (leaves of `Pilot/MF/Leaves.lean`): particle-symbol cells (the documents' own renderings, not literal listing fields), the disposition and evidence columns (D class, contract B6), the 'Same ...' I cells (no printed value; checked by same_cells), the T whole-energy cells of the quark entries, and the 770-cell T.ROW.r.s join of the closing table to the space appendices (leaf Pilot.Leaf.rowjoin_T_coordinates). -/

namespace Pilot.Instance.RowJoin
open Pilot.MF.Data

/-- A frozen row (`evidence/III-pat/particles_summary.md` line `8 + r`): r, Entry, Listing name, Charge, J, Rest energy, verbatim. -/
structure SRow where
  r : ℕ
  entry : String
  name : String
  charge : String
  j : String
  energy : String
  deriving DecidableEq

def sourceRows : List SRow := [
  ⟨1, "S003", "e-", "-1", "1/2", "0.51099895069+-0.00000000016 MeV [S003M; AC]"⟩,
  ⟨2, "S003", "e+", "+1", "1/2", "0.51099895069+-0.00000000016 MeV [S003M; AC]"⟩,
  ⟨3, "S004", "mu-", "-1", "1/2", "105.6583755+-0.0000023 MeV [S004M; AC]"⟩,
  ⟨4, "S004", "mu+", "+1", "1/2", "105.6583755+-0.0000023 MeV [S004M; AC]"⟩,
  ⟨5, "S035", "tau-", "-1", "1/2", "1776.93+-0.09 MeV [S035M; AC]"⟩,
  ⟨6, "S035", "tau+", "+1", "1/2", "1776.93+-0.09 MeV [S035M; AC]"⟩,
  ⟨7, "S001", "nu_e", "0", "1/2", ""⟩,
  ⟨8, "S001", "nubar_e", "0", "1/2", ""⟩,
  ⟨9, "S002", "nu_mu", "0", "1/2", ""⟩,
  ⟨10, "S002", "nubar_mu", "0", "1/2", ""⟩,
  ⟨11, "S036", "nu_tau", "0", "1/2", ""⟩,
  ⟨12, "S036", "nubar_tau", "0", "1/2", ""⟩,
  ⟨13, "Q001", "d", "-1/3", "1/2", "4.70+-0.07 MeV [Q001M; V]"⟩,
  ⟨14, "Q001", "dbar", "+1/3", "1/2", "4.70+-0.07 MeV [Q001M; V]"⟩,
  ⟨15, "Q002", "u", "+2/3", "1/2", "2.16+-0.07 MeV [Q002M; V]"⟩,
  ⟨16, "Q002", "ubar", "-2/3", "1/2", "2.16+-0.07 MeV [Q002M; V]"⟩,
  ⟨17, "Q003", "s", "-1/3", "1/2", "92.9 +-0.7 MeV [Q003M; V]"⟩,
  ⟨18, "Q003", "sbar", "+1/3", "1/2", "92.9 +-0.7 MeV [Q003M; V]"⟩,
  ⟨19, "Q004", "c", "+2/3", "1/2", "1.2729+-0.0045 GeV [Q004M; V]"⟩,
  ⟨20, "Q004", "cbar", "-2/3", "1/2", "1.2729+-0.0045 GeV [Q004M; V]"⟩,
  ⟨21, "Q005", "b", "-1/3", "1/2", "4.186+-0.006 GeV [Q005M; V]"⟩,
  ⟨22, "Q005", "bbar", "+1/3", "1/2", "4.186+-0.006 GeV [Q005M; V]"⟩,
  ⟨23, "Q007", "t", "+2/3", "1/2", "172.60+-0.27 GeV [Q007TP; AC]"⟩,
  ⟨24, "Q007", "tbar", "-2/3", "1/2", "172.60+-0.27 GeV [Q007TP; AC]"⟩,
  ⟨25, "Q123", "(no particle row: a joint entry)", "", "", "2.16+-0.07 MeV [Q123UM; V]"⟩,
  ⟨26, "S000", "gamma", "0", "1", "<1 E-18 eV (upper limit) [S000M; L]"⟩,
  ⟨27, "G021", "g", "0", "1", ""⟩,
  ⟨28, "S043", "W+", "+1", "1", "80.3625 +-0.0077 GeV [S043M; V]"⟩,
  ⟨29, "S043", "W-", "-1", "1", "80.3625 +-0.0077 GeV [S043M; V]"⟩,
  ⟨30, "S044", "Z0", "0", "1", "91.1879+-0.0020 GeV [S044M; AC]"⟩,
  ⟨31, "S126", "H", "0", "0", "125.13+-0.11 GeV [S126M; AC]"⟩,
  ⟨32, "S016", "p", "+1", "1/2", "938.27208943+-0.00000029 MeV [S016M; V]"⟩,
  ⟨33, "S016", "pbar", "-1", "1/2", "938.27208943+-0.00000029 MeV [S016M; V]"⟩,
  ⟨34, "S017", "n", "0", "1/2", "939.5654219+-0.0000005 MeV [S017M; AC]"⟩,
  ⟨35, "S017", "nbar", "0", "1/2", "939.5654219+-0.0000005 MeV [S017M; AC]"⟩,
  ⟨36, "S018", "Lambda0", "0", "1/2", "1115.683+-0.006 MeV [S018M; FC]"⟩,
  ⟨37, "S018", "Lambdabar0", "0", "1/2", "1115.683+-0.006 MeV [S018M; FC]"⟩,
  ⟨38, "S019", "Sigma+", "+1", "1/2", "1189.37+-0.07 MeV [S019M; FC]"⟩,
  ⟨39, "S019", "Sigmabar-", "-1", "1/2", "1189.37+-0.07 MeV [S019M; FC]"⟩,
  ⟨40, "S021", "Sigma0", "0", "1/2", "1192.642+-0.024 MeV [S021M; FC]"⟩,
  ⟨41, "S021", "Sigmabar0", "0", "1/2", "1192.642+-0.024 MeV [S021M; FC]"⟩,
  ⟨42, "S020", "Sigma-", "-1", "1/2", "1197.449+-0.029 MeV [S020M; FC]"⟩,
  ⟨43, "S020", "Sigmabar+", "+1", "1/2", "1197.449+-0.029 MeV [S020M; FC]"⟩,
  ⟨44, "S023", "Xi0", "0", "1/2", "1314.86+-0.20 MeV [S023M; FC]"⟩,
  ⟨45, "S023", "Xibar0", "0", "1/2", "1314.86+-0.20 MeV [S023M; FC]"⟩,
  ⟨46, "S022", "Xi-", "-1", "1/2", "1321.71+-0.07 MeV [S022M; FC]"⟩,
  ⟨47, "S022", "Xibar+", "+1", "1/2", "1321.71+-0.07 MeV [S022M; FC]"⟩,
  ⟨48, "S024", "Omega-", "-1", "3/2", "1672.45+-0.29 MeV [S024M; FC]"⟩,
  ⟨49, "S024", "Omegabar+", "+1", "3/2", "1672.45+-0.29 MeV [S024M; FC]"⟩,
  ⟨50, "B033", "Delta(1232)-", "-1", "3/2", "1230 TO 1232 TO 1234 MeV (range) [B033M; E]"⟩,
  ⟨51, "B033", "Deltabar(1232)+", "+1", "3/2", "1230 TO 1232 TO 1234 MeV (range) [B033M; E]"⟩,
  ⟨52, "B033", "Delta(1232)0", "0", "3/2", "1230 TO 1232 TO 1234 MeV (range) [B033M; E]"⟩,
  ⟨53, "B033", "Deltabar(1232)0", "0", "3/2", "1230 TO 1232 TO 1234 MeV (range) [B033M; E]"⟩,
  ⟨54, "B033", "Delta(1232)+", "+1", "3/2", "1230 TO 1232 TO 1234 MeV (range) [B033M; E]"⟩,
  ⟨55, "B033", "Deltabar(1232)-", "-1", "3/2", "1230 TO 1232 TO 1234 MeV (range) [B033M; E]"⟩,
  ⟨56, "B033", "Delta(1232)++", "+2", "3/2", "1230 TO 1232 TO 1234 MeV (range) [B033M; E]"⟩,
  ⟨57, "B033", "Deltabar(1232)--", "-2", "3/2", "1230 TO 1232 TO 1234 MeV (range) [B033M; E]"⟩,
  ⟨58, "S033", "Lambda_c()+", "+1", "1/2", "2286.46+-0.14 MeV [S033M; FC]"⟩,
  ⟨59, "S033", "Lambdabar_c()-", "-1", "1/2", "2286.46+-0.14 MeV [S033M; FC]"⟩,
  ⟨60, "B104", "Sigma_c(2455)0", "0", "1/2", "2453.97+-0.14 MeV [B104M++; FC]"⟩,
  ⟨61, "B104", "Sigmabar_c(2455)0", "0", "1/2", "2453.97+-0.14 MeV [B104M++; FC]"⟩,
  ⟨62, "B104", "Sigma_c(2455)+", "+1", "1/2", "2453.97+-0.14 MeV [B104M++; FC]"⟩,
  ⟨63, "B104", "Sigmabar_c(2455)-", "-1", "1/2", "2453.97+-0.14 MeV [B104M++; FC]"⟩,
  ⟨64, "B104", "Sigma_c(2455)++", "+2", "1/2", "2453.97+-0.14 MeV [B104M++; FC]"⟩,
  ⟨65, "B104", "Sigmabar_c(2455)--", "-2", "1/2", "2453.97+-0.14 MeV [B104M++; FC]"⟩,
  ⟨66, "S048", "Xi_c()0", "0", "1/2", "2470.50+-0.25 MeV [S048M; FC]"⟩,
  ⟨67, "S048", "Xibar_c()0", "0", "1/2", "2470.50+-0.25 MeV [S048M; FC]"⟩,
  ⟨68, "S047", "Omega_c()0", "0", "1/2", "2695.3+-0.4 MeV [S047M; FC]"⟩,
  ⟨69, "S047", "Omegabar_c()0", "0", "1/2", "2695.3+-0.4 MeV [S047M; FC]"⟩,
  ⟨70, "S068", "Xi_cc()++", "+2", "?", "3621.6+-0.4 MeV [S068M; AC]"⟩,
  ⟨71, "S068", "Xi_cc()--", "-2", "?", "3621.6+-0.4 MeV [S068M; AC]"⟩,
  ⟨72, "S040", "Lambda_b()0", "0", "1/2", "5619.57+-0.16 MeV [S040M; AC]"⟩,
  ⟨73, "S040", "Lambdabar_b()0", "0", "1/2", "5619.57+-0.16 MeV [S040M; AC]"⟩,
  ⟨74, "S026", "Sigma_b()-", "-1", "1/2", "5810.56+-0.25 MeV [S026M+; AC]"⟩,
  ⟨75, "S026", "Sigmabar_b()+", "+1", "1/2", "5810.56+-0.25 MeV [S026M+; AC]"⟩,
  ⟨76, "S026", "Sigma_b()0", "0", "1/2", "5810.56+-0.25 MeV [S026M+; AC]"⟩,
  ⟨77, "S026", "Sigmabar_b()0", "0", "1/2", "5810.56+-0.25 MeV [S026M+; AC]"⟩,
  ⟨78, "S026", "Sigma_b()+", "+1", "1/2", "5810.56+-0.25 MeV [S026M+; AC]"⟩,
  ⟨79, "S026", "Sigmabar_b()-", "-1", "1/2", "5810.56+-0.25 MeV [S026M+; AC]"⟩,
  ⟨80, "S008", "pi+", "+1", "0", "139.57039+-0.00018 MeV [S008M; FC]"⟩,
  ⟨81, "S008", "pi-", "-1", "0", "139.57039+-0.00018 MeV [S008M; FC]"⟩,
  ⟨82, "S009", "pi0", "0", "0", "134.9768+-0.0005 MeV [S009M; FC]"⟩,
  ⟨83, "S010", "K+", "+1", "0", "493.677+-0.015 MeV [S010M; FC]"⟩,
  ⟨84, "S010", "K-", "-1", "0", "493.677+-0.015 MeV [S010M; FC]"⟩,
  ⟨85, "S011", "K0", "0", "0", "497.611+-0.013 MeV [S011M; FC]"⟩,
  ⟨86, "S011", "Kbar0", "0", "0", "497.611+-0.013 MeV [S011M; FC]"⟩,
  ⟨87, "S012", "K(S)0", "0", "0", ""⟩,
  ⟨88, "S013", "K(L)0", "0", "0", ""⟩,
  ⟨89, "S014", "eta", "0", "0", "547.862+-0.017 MeV [S014M; AC]"⟩,
  ⟨90, "S031", "D+", "+1", "0", "1869.66+-0.05 MeV [S031M; FC]"⟩,
  ⟨91, "S031", "D-", "-1", "0", "1869.66+-0.05 MeV [S031M; FC]"⟩,
  ⟨92, "S032", "D0", "0", "0", "1864.84+-0.04 MeV [S032M; FC]"⟩,
  ⟨93, "S032", "Dbar0", "0", "0", "1864.84+-0.04 MeV [S032M; FC]"⟩,
  ⟨94, "S034", "D_s()+", "+1", "0", "1968.35+-0.07 MeV [S034M; FC]"⟩,
  ⟨95, "S034", "D_s()-", "-1", "0", "1968.35+-0.07 MeV [S034M; FC]"⟩,
  ⟨96, "S041", "B+", "+1", "0", "5279.41+-0.07 MeV [S041M; FC]"⟩,
  ⟨97, "S041", "B-", "-1", "0", "5279.41+-0.07 MeV [S041M; FC]"⟩,
  ⟨98, "S042", "B0", "0", "0", "5279.72+-0.08 MeV [S042M; FC]"⟩,
  ⟨99, "S042", "Bbar0", "0", "0", "5279.72+-0.08 MeV [S042M; FC]"⟩,
  ⟨100, "S086", "B_s()0", "0", "0", "5366.93+-0.10 MeV [S086M; FC]"⟩,
  ⟨101, "S086", "Bbar_s()0", "0", "0", "5366.93+-0.10 MeV [S086M; FC]"⟩,
  ⟨102, "S091", "B_c()+", "+1", "0", "6274.47+-0.32 MeV [S091M; AC]"⟩,
  ⟨103, "S091", "B_c()-", "-1", "0", "6274.47+-0.32 MeV [S091M; AC]"⟩,
  ⟨104, "M070", "J/psi(1S)", "0", "1", "3096.900+-0.006 MeV [M070M; AC]"⟩,
  ⟨105, "M049", "Upsilon(1S)", "0", "1", "9460.40+-0.10 MeV [M049M; AC]"⟩,
  ⟨106, "B185", "P_c_cbar(4312)+", "+1", "?", "4311.9+7.0-0.9 MeV [B185M; AC]"⟩,
  ⟨107, "M210", "T_c_cbar_1(3900)+", "+1", "1", "3886.7+-2.3 MeV [M210M; AC]"⟩,
  ⟨108, "M265", "T_c_c(3875)+", "+1", "?", "(3874.75+-0.10) - i (0.024+0.001-0.007) MeV [M265TMG; V]"⟩,
  ⟨109, "S065", "Xi_cc()+", "+1", "?", "3518.9+-0.9 MeV [S065M; AC]"⟩,
  ⟨110, "S065", "Xibar_cc()-", "-1", "?", "3518.9+-0.9 MeV [S065M; AC]"⟩
]

theorem sourceRows_numbered : sourceRows.map (·.r) = List.range' 1 110 := by decide +kernel

/-- A target row: table letter, row r, its line in the target document and its first cells, verbatim. -/
structure TRow where
  doc : String
  r : ℕ
  line : ℕ
  cells : List String
  deriving DecidableEq

def targetRows_0 : List TRow := [
  ⟨"Q", 1, 72, ["9", "S003 \\(e^-\\)", "−1"]⟩,
  ⟨"Q", 2, 73, ["10", "S003 \\(e^+\\)", "+1"]⟩,
  ⟨"Q", 3, 74, ["11", "S004 \\(\\mu^-\\)", "−1"]⟩,
  ⟨"Q", 4, 75, ["12", "S004 \\(\\mu^+\\)", "+1"]⟩,
  ⟨"Q", 5, 76, ["13", "S035 \\(\\tau^-\\)", "−1"]⟩,
  ⟨"Q", 6, 77, ["14", "S035 \\(\\tau^+\\)", "+1"]⟩,
  ⟨"Q", 7, 78, ["15", "S001 \\(\\nu_e\\)", "0"]⟩,
  ⟨"Q", 8, 79, ["16", "S001 \\(\\bar\\nu_e\\)", "0"]⟩,
  ⟨"Q", 9, 80, ["17", "S002 \\(\\nu_\\mu\\)", "0"]⟩,
  ⟨"Q", 10, 81, ["18", "S002 \\(\\bar\\nu_\\mu\\)", "0"]⟩,
  ⟨"Q", 11, 82, ["19", "S036 \\(\\nu_\\tau\\)", "0"]⟩,
  ⟨"Q", 12, 83, ["20", "S036 \\(\\bar\\nu_\\tau\\)", "0"]⟩,
  ⟨"Q", 13, 84, ["21", "Q001 \\(d\\)", "−1/3"]⟩,
  ⟨"Q", 14, 85, ["22", "Q001 \\(\\bar d\\)", "+1/3"]⟩,
  ⟨"Q", 15, 86, ["23", "Q002 \\(u\\)", "+2/3"]⟩,
  ⟨"Q", 16, 87, ["24", "Q002 \\(\\bar u\\)", "−2/3"]⟩,
  ⟨"Q", 17, 88, ["25", "Q003 \\(s\\)", "−1/3"]⟩,
  ⟨"Q", 18, 89, ["26", "Q003 \\(\\bar s\\)", "+1/3"]⟩,
  ⟨"Q", 19, 90, ["27", "Q004 \\(c\\)", "+2/3"]⟩,
  ⟨"Q", 20, 91, ["28", "Q004 \\(\\bar c\\)", "−2/3"]⟩,
  ⟨"Q", 21, 92, ["29", "Q005 \\(b\\)", "−1/3"]⟩,
  ⟨"Q", 22, 93, ["30", "Q005 \\(\\bar b\\)", "+1/3"]⟩,
  ⟨"Q", 23, 94, ["31", "Q007 \\(t\\)", "+2/3"]⟩,
  ⟨"Q", 24, 95, ["32", "Q007 \\(\\bar t\\)", "−2/3"]⟩,
  ⟨"Q", 25, 96, ["33", "Q123 joint \\(u,d,s\\) entry", "—"]⟩,
  ⟨"Q", 26, 97, ["34", "S000 \\(\\gamma\\)", "0"]⟩,
  ⟨"Q", 27, 98, ["35", "G021 gluon", "0"]⟩,
  ⟨"Q", 28, 99, ["36", "S043 \\(W^+\\)", "+1"]⟩,
  ⟨"Q", 29, 100, ["37", "S043 \\(W^-\\)", "−1"]⟩,
  ⟨"Q", 30, 101, ["38", "S044 \\(Z^0\\)", "0"]⟩,
  ⟨"Q", 31, 102, ["39", "S126 \\(H\\)", "0"]⟩,
  ⟨"Q", 32, 103, ["40", "S016 \\(p\\)", "+1"]⟩,
  ⟨"Q", 33, 104, ["41", "S016 \\(\\bar p\\)", "−1"]⟩,
  ⟨"Q", 34, 105, ["42", "S017 \\(n\\)", "0"]⟩,
  ⟨"Q", 35, 106, ["43", "S017 \\(\\bar n\\)", "0"]⟩,
  ⟨"Q", 36, 107, ["44", "S018 \\(\\Lambda^0\\)", "0"]⟩,
  ⟨"Q", 37, 108, ["45", "S018 \\(\\bar\\Lambda^0\\)", "0"]⟩,
  ⟨"Q", 38, 109, ["46", "S019 \\(\\Sigma^+\\)", "+1"]⟩,
  ⟨"Q", 39, 110, ["47", "S019 \\(\\bar\\Sigma^-\\)", "−1"]⟩,
  ⟨"Q", 40, 111, ["48", "S021 \\(\\Sigma^0\\)", "0"]⟩,
  ⟨"Q", 41, 112, ["49", "S021 \\(\\bar\\Sigma^0\\)", "0"]⟩,
  ⟨"Q", 42, 113, ["50", "S020 \\(\\Sigma^-\\)", "−1"]⟩,
  ⟨"Q", 43, 114, ["51", "S020 \\(\\bar\\Sigma^+\\)", "+1"]⟩,
  ⟨"Q", 44, 115, ["52", "S023 \\(\\Xi^0\\)", "0"]⟩,
  ⟨"Q", 45, 116, ["53", "S023 \\(\\bar\\Xi^0\\)", "0"]⟩,
  ⟨"Q", 46, 117, ["54", "S022 \\(\\Xi^-\\)", "−1"]⟩,
  ⟨"Q", 47, 118, ["55", "S022 \\(\\bar\\Xi^+\\)", "+1"]⟩,
  ⟨"Q", 48, 119, ["56", "S024 \\(\\Omega^-\\)", "−1"]⟩,
  ⟨"Q", 49, 120, ["57", "S024 \\(\\bar\\Omega^+\\)", "+1"]⟩,
  ⟨"Q", 50, 121, ["58", "B033 \\(\\Delta^-\\)", "−1"]⟩,
  ⟨"Q", 51, 122, ["59", "B033 \\(\\bar\\Delta^+\\)", "+1"]⟩,
  ⟨"Q", 52, 123, ["60", "B033 \\(\\Delta^0\\)", "0"]⟩,
  ⟨"Q", 53, 124, ["61", "B033 \\(\\bar\\Delta^0\\)", "0"]⟩,
  ⟨"Q", 54, 125, ["62", "B033 \\(\\Delta^+\\)", "+1"]⟩,
  ⟨"Q", 55, 126, ["63", "B033 \\(\\bar\\Delta^-\\)", "−1"]⟩,
  ⟨"Q", 56, 127, ["64", "B033 \\(\\Delta^{++}\\)", "+2"]⟩,
  ⟨"Q", 57, 128, ["65", "B033 \\(\\bar\\Delta^{--}\\)", "−2"]⟩,
  ⟨"Q", 58, 129, ["66", "S033 \\(\\Lambda_c^+\\)", "+1"]⟩,
  ⟨"Q", 59, 130, ["67", "S033 \\(\\bar\\Lambda_c^-\\)", "−1"]⟩,
  ⟨"Q", 60, 131, ["68", "B104 \\(\\Sigma_c^0(2455)\\)", "0"]⟩,
  ⟨"Q", 61, 132, ["69", "B104 \\(\\bar\\Sigma_c^0(2455)\\)", "0"]⟩,
  ⟨"Q", 62, 133, ["70", "B104 \\(\\Sigma_c^+(2455)\\)", "+1"]⟩,
  ⟨"Q", 63, 134, ["71", "B104 \\(\\bar\\Sigma_c^-(2455)\\)", "−1"]⟩,
  ⟨"Q", 64, 135, ["72", "B104 \\(\\Sigma_c^{++}(2455)\\)", "+2"]⟩,
  ⟨"Q", 65, 136, ["73", "B104 \\(\\bar\\Sigma_c^{--}(2455)\\)", "−2"]⟩,
  ⟨"Q", 66, 137, ["74", "S048 \\(\\Xi_c^0\\)", "0"]⟩,
  ⟨"Q", 67, 138, ["75", "S048 \\(\\bar\\Xi_c^0\\)", "0"]⟩,
  ⟨"Q", 68, 139, ["76", "S047 \\(\\Omega_c^0\\)", "0"]⟩,
  ⟨"Q", 69, 140, ["77", "S047 \\(\\bar\\Omega_c^0\\)", "0"]⟩,
  ⟨"Q", 70, 141, ["78", "S068 \\(\\Xi_{cc}^{++}\\)", "+2"]⟩,
  ⟨"Q", 71, 142, ["79", "S068 \\(\\bar\\Xi_{cc}^{--}\\)", "−2"]⟩,
  ⟨"Q", 72, 143, ["80", "S040 \\(\\Lambda_b^0\\)", "0"]⟩,
  ⟨"Q", 73, 144, ["81", "S040 \\(\\bar\\Lambda_b^0\\)", "0"]⟩,
  ⟨"Q", 74, 145, ["82", "S026 \\(\\Sigma_b^-\\)", "−1"]⟩,
  ⟨"Q", 75, 146, ["83", "S026 \\(\\bar\\Sigma_b^+\\)", "+1"]⟩,
  ⟨"Q", 76, 147, ["84", "S026 \\(\\Sigma_b^0\\)", "0"]⟩,
  ⟨"Q", 77, 148, ["85", "S026 \\(\\bar\\Sigma_b^0\\)", "0"]⟩,
  ⟨"Q", 78, 149, ["86", "S026 \\(\\Sigma_b^+\\)", "+1"]⟩,
  ⟨"Q", 79, 150, ["87", "S026 \\(\\bar\\Sigma_b^-\\)", "−1"]⟩,
  ⟨"Q", 80, 151, ["88", "S008 \\(\\pi^+\\)", "+1"]⟩,
  ⟨"Q", 81, 152, ["89", "S008 \\(\\pi^-\\)", "−1"]⟩,
  ⟨"Q", 82, 153, ["90", "S009 \\(\\pi^0\\)", "0"]⟩,
  ⟨"Q", 83, 154, ["91", "S010 \\(K^+\\)", "+1"]⟩,
  ⟨"Q", 84, 155, ["92", "S010 \\(K^-\\)", "−1"]⟩,
  ⟨"Q", 85, 156, ["93", "S011 \\(K^0\\)", "0"]⟩,
  ⟨"Q", 86, 157, ["94", "S011 \\(\\bar K^0\\)", "0"]⟩,
  ⟨"Q", 87, 158, ["95", "S012 \\(K_S^0\\)", "0"]⟩,
  ⟨"Q", 88, 159, ["96", "S013 \\(K_L^0\\)", "0"]⟩,
  ⟨"Q", 89, 160, ["97", "S014 \\(\\eta\\)", "0"]⟩,
  ⟨"Q", 90, 161, ["98", "S031 \\(D^+\\)", "+1"]⟩,
  ⟨"Q", 91, 162, ["99", "S031 \\(D^-\\)", "−1"]⟩,
  ⟨"Q", 92, 163, ["100", "S032 \\(D^0\\)", "0"]⟩,
  ⟨"Q", 93, 164, ["101", "S032 \\(\\bar D^0\\)", "0"]⟩,
  ⟨"Q", 94, 165, ["102", "S034 \\(D_s^+\\)", "+1"]⟩,
  ⟨"Q", 95, 166, ["103", "S034 \\(D_s^-\\)", "−1"]⟩,
  ⟨"Q", 96, 167, ["104", "S041 \\(B^+\\)", "+1"]⟩,
  ⟨"Q", 97, 168, ["105", "S041 \\(B^-\\)", "−1"]⟩,
  ⟨"Q", 98, 169, ["106", "S042 \\(B^0\\)", "0"]⟩,
  ⟨"Q", 99, 170, ["107", "S042 \\(\\bar B^0\\)", "0"]⟩,
  ⟨"Q", 100, 171, ["108", "S086 \\(B_s^0\\)", "0"]⟩
]

def targetRows_1 : List TRow := [
  ⟨"Q", 101, 172, ["109", "S086 \\(\\bar B_s^0\\)", "0"]⟩,
  ⟨"Q", 102, 173, ["110", "S091 \\(B_c^+\\)", "+1"]⟩,
  ⟨"Q", 103, 174, ["111", "S091 \\(B_c^-\\)", "−1"]⟩,
  ⟨"Q", 104, 175, ["112", "M070 \\(J/\\psi\\)", "0"]⟩,
  ⟨"Q", 105, 176, ["113", "M049 \\(\\Upsilon(1S)\\)", "0"]⟩,
  ⟨"Q", 106, 177, ["114", "B185 \\(P_c(4312)^+\\)", "+1"]⟩,
  ⟨"Q", 107, 178, ["115", "M210 \\(Z_c(3900)^+\\)", "+1"]⟩,
  ⟨"Q", 108, 179, ["116", "M265 \\(T_{cc}^+\\)", "+1"]⟩,
  ⟨"Q", 109, 180, ["117", "S065 \\(\\Xi_{cc}^+\\)", "+1"]⟩,
  ⟨"Q", 110, 181, ["118", "S065 \\(\\bar\\Xi_{cc}^-\\)", "−1"]⟩,
  ⟨"C", 1, 54, ["9", "S003"]⟩,
  ⟨"C", 2, 55, ["10", "S003"]⟩,
  ⟨"C", 3, 56, ["11", "S004"]⟩,
  ⟨"C", 4, 57, ["12", "S004"]⟩,
  ⟨"C", 5, 58, ["13", "S035"]⟩,
  ⟨"C", 6, 59, ["14", "S035"]⟩,
  ⟨"C", 7, 60, ["15", "S001"]⟩,
  ⟨"C", 8, 61, ["16", "S001"]⟩,
  ⟨"C", 9, 62, ["17", "S002"]⟩,
  ⟨"C", 10, 63, ["18", "S002"]⟩,
  ⟨"C", 11, 64, ["19", "S036"]⟩,
  ⟨"C", 12, 65, ["20", "S036"]⟩,
  ⟨"C", 13, 66, ["21", "Q001"]⟩,
  ⟨"C", 14, 67, ["22", "Q001"]⟩,
  ⟨"C", 15, 68, ["23", "Q002"]⟩,
  ⟨"C", 16, 69, ["24", "Q002"]⟩,
  ⟨"C", 17, 70, ["25", "Q003"]⟩,
  ⟨"C", 18, 71, ["26", "Q003"]⟩,
  ⟨"C", 19, 72, ["27", "Q004"]⟩,
  ⟨"C", 20, 73, ["28", "Q004"]⟩,
  ⟨"C", 21, 74, ["29", "Q005"]⟩,
  ⟨"C", 22, 75, ["30", "Q005"]⟩,
  ⟨"C", 23, 76, ["31", "Q007"]⟩,
  ⟨"C", 24, 77, ["32", "Q007"]⟩,
  ⟨"C", 25, 78, ["33", "Q123"]⟩,
  ⟨"C", 26, 79, ["34", "S000"]⟩,
  ⟨"C", 27, 80, ["35", "G021"]⟩,
  ⟨"C", 28, 81, ["36", "S043"]⟩,
  ⟨"C", 29, 82, ["37", "S043"]⟩,
  ⟨"C", 30, 83, ["38", "S044"]⟩,
  ⟨"C", 31, 84, ["39", "S126"]⟩,
  ⟨"C", 32, 85, ["40", "S016"]⟩,
  ⟨"C", 33, 86, ["41", "S016"]⟩,
  ⟨"C", 34, 87, ["42", "S017"]⟩,
  ⟨"C", 35, 88, ["43", "S017"]⟩,
  ⟨"C", 36, 89, ["44", "S018"]⟩,
  ⟨"C", 37, 90, ["45", "S018"]⟩,
  ⟨"C", 38, 91, ["46", "S019"]⟩,
  ⟨"C", 39, 92, ["47", "S019"]⟩,
  ⟨"C", 40, 93, ["48", "S021"]⟩,
  ⟨"C", 41, 94, ["49", "S021"]⟩,
  ⟨"C", 42, 95, ["50", "S020"]⟩,
  ⟨"C", 43, 96, ["51", "S020"]⟩,
  ⟨"C", 44, 97, ["52", "S023"]⟩,
  ⟨"C", 45, 98, ["53", "S023"]⟩,
  ⟨"C", 46, 99, ["54", "S022"]⟩,
  ⟨"C", 47, 100, ["55", "S022"]⟩,
  ⟨"C", 48, 101, ["56", "S024"]⟩,
  ⟨"C", 49, 102, ["57", "S024"]⟩,
  ⟨"C", 50, 103, ["58", "B033"]⟩,
  ⟨"C", 51, 104, ["59", "B033"]⟩,
  ⟨"C", 52, 105, ["60", "B033"]⟩,
  ⟨"C", 53, 106, ["61", "B033"]⟩,
  ⟨"C", 54, 107, ["62", "B033"]⟩,
  ⟨"C", 55, 108, ["63", "B033"]⟩,
  ⟨"C", 56, 109, ["64", "B033"]⟩,
  ⟨"C", 57, 110, ["65", "B033"]⟩,
  ⟨"C", 58, 111, ["66", "S033"]⟩,
  ⟨"C", 59, 112, ["67", "S033"]⟩,
  ⟨"C", 60, 113, ["68", "B104"]⟩,
  ⟨"C", 61, 114, ["69", "B104"]⟩,
  ⟨"C", 62, 115, ["70", "B104"]⟩,
  ⟨"C", 63, 116, ["71", "B104"]⟩,
  ⟨"C", 64, 117, ["72", "B104"]⟩,
  ⟨"C", 65, 118, ["73", "B104"]⟩,
  ⟨"C", 66, 119, ["74", "S048"]⟩,
  ⟨"C", 67, 120, ["75", "S048"]⟩,
  ⟨"C", 68, 121, ["76", "S047"]⟩,
  ⟨"C", 69, 122, ["77", "S047"]⟩,
  ⟨"C", 70, 123, ["78", "S068"]⟩,
  ⟨"C", 71, 124, ["79", "S068"]⟩,
  ⟨"C", 72, 125, ["80", "S040"]⟩,
  ⟨"C", 73, 126, ["81", "S040"]⟩,
  ⟨"C", 74, 127, ["82", "S026"]⟩,
  ⟨"C", 75, 128, ["83", "S026"]⟩,
  ⟨"C", 76, 129, ["84", "S026"]⟩,
  ⟨"C", 77, 130, ["85", "S026"]⟩,
  ⟨"C", 78, 131, ["86", "S026"]⟩,
  ⟨"C", 79, 132, ["87", "S026"]⟩,
  ⟨"C", 80, 133, ["88", "S008"]⟩,
  ⟨"C", 81, 134, ["89", "S008"]⟩,
  ⟨"C", 82, 135, ["90", "S009"]⟩,
  ⟨"C", 83, 136, ["91", "S010"]⟩,
  ⟨"C", 84, 137, ["92", "S010"]⟩,
  ⟨"C", 85, 138, ["93", "S011"]⟩,
  ⟨"C", 86, 139, ["94", "S011"]⟩,
  ⟨"C", 87, 140, ["95", "S012"]⟩,
  ⟨"C", 88, 141, ["96", "S013"]⟩,
  ⟨"C", 89, 142, ["97", "S014"]⟩,
  ⟨"C", 90, 143, ["98", "S031"]⟩
]

def targetRows_2 : List TRow := [
  ⟨"C", 91, 144, ["99", "S031"]⟩,
  ⟨"C", 92, 145, ["100", "S032"]⟩,
  ⟨"C", 93, 146, ["101", "S032"]⟩,
  ⟨"C", 94, 147, ["102", "S034"]⟩,
  ⟨"C", 95, 148, ["103", "S034"]⟩,
  ⟨"C", 96, 149, ["104", "S041"]⟩,
  ⟨"C", 97, 150, ["105", "S041"]⟩,
  ⟨"C", 98, 151, ["106", "S042"]⟩,
  ⟨"C", 99, 152, ["107", "S042"]⟩,
  ⟨"C", 100, 153, ["108", "S086"]⟩,
  ⟨"C", 101, 154, ["109", "S086"]⟩,
  ⟨"C", 102, 155, ["110", "S091"]⟩,
  ⟨"C", 103, 156, ["111", "S091"]⟩,
  ⟨"C", 104, 157, ["112", "M070"]⟩,
  ⟨"C", 105, 158, ["113", "M049"]⟩,
  ⟨"C", 106, 159, ["114", "B185"]⟩,
  ⟨"C", 107, 160, ["115", "M210"]⟩,
  ⟨"C", 108, 161, ["116", "M265"]⟩,
  ⟨"C", 109, 162, ["117", "S065"]⟩,
  ⟨"C", 110, 163, ["118", "S065"]⟩,
  ⟨"F", 1, 56, ["1", "\\(e^-\\), S003"]⟩,
  ⟨"F", 2, 57, ["2", "\\(e^+\\), S003"]⟩,
  ⟨"F", 3, 58, ["3", "\\(\\mu^-\\), S004"]⟩,
  ⟨"F", 4, 59, ["4", "\\(\\mu^+\\), S004"]⟩,
  ⟨"F", 5, 60, ["5", "\\(\\tau^-\\), S035"]⟩,
  ⟨"F", 6, 61, ["6", "\\(\\tau^+\\), S035"]⟩,
  ⟨"F", 7, 62, ["7", "\\(\\nu_e\\), S001"]⟩,
  ⟨"F", 8, 63, ["8", "\\(\\bar\\nu_e\\), S001"]⟩,
  ⟨"F", 9, 64, ["9", "\\(\\nu_\\mu\\), S002"]⟩,
  ⟨"F", 10, 65, ["10", "\\(\\bar\\nu_\\mu\\), S002"]⟩,
  ⟨"F", 11, 66, ["11", "\\(\\nu_\\tau\\), S036"]⟩,
  ⟨"F", 12, 67, ["12", "\\(\\bar\\nu_\\tau\\), S036"]⟩,
  ⟨"F", 13, 68, ["13", "\\(d\\), Q001"]⟩,
  ⟨"F", 14, 69, ["14", "\\(\\bar d\\), Q001"]⟩,
  ⟨"F", 15, 70, ["15", "\\(u\\), Q002"]⟩,
  ⟨"F", 16, 71, ["16", "\\(\\bar u\\), Q002"]⟩,
  ⟨"F", 17, 72, ["17", "\\(s\\), Q003"]⟩,
  ⟨"F", 18, 73, ["18", "\\(\\bar s\\), Q003"]⟩,
  ⟨"F", 19, 74, ["19", "\\(c\\), Q004"]⟩,
  ⟨"F", 20, 75, ["20", "\\(\\bar c\\), Q004"]⟩,
  ⟨"F", 21, 76, ["21", "\\(b\\), Q005"]⟩,
  ⟨"F", 22, 77, ["22", "\\(\\bar b\\), Q005"]⟩,
  ⟨"F", 23, 78, ["23", "\\(t\\), Q007"]⟩,
  ⟨"F", 24, 79, ["24", "\\(\\bar t\\), Q007"]⟩,
  ⟨"F", 25, 80, ["25", "Q123"]⟩,
  ⟨"F", 26, 81, ["26", "\\(\\gamma\\), S000"]⟩,
  ⟨"F", 27, 82, ["27", "\\(g\\), G021"]⟩,
  ⟨"F", 28, 83, ["28", "\\(W^+\\), S043"]⟩,
  ⟨"F", 29, 84, ["29", "\\(W^-\\), S043"]⟩,
  ⟨"F", 30, 85, ["30", "\\(Z^0\\), S044"]⟩,
  ⟨"F", 31, 86, ["31", "\\(H\\), S126"]⟩,
  ⟨"F", 32, 87, ["32", "\\(p\\), S016"]⟩,
  ⟨"F", 33, 88, ["33", "\\(\\bar p\\), S016"]⟩,
  ⟨"F", 34, 89, ["34", "\\(n\\), S017"]⟩,
  ⟨"F", 35, 90, ["35", "\\(\\bar n\\), S017"]⟩,
  ⟨"F", 36, 91, ["36", "\\(\\Lambda^0\\), S018"]⟩,
  ⟨"F", 37, 92, ["37", "\\(\\bar\\Lambda^0\\), S018"]⟩,
  ⟨"F", 38, 93, ["38", "\\(\\Sigma^+\\), S019"]⟩,
  ⟨"F", 39, 94, ["39", "\\(\\bar\\Sigma^-\\), S019"]⟩,
  ⟨"F", 40, 95, ["40", "\\(\\Sigma^0\\), S021"]⟩,
  ⟨"F", 41, 96, ["41", "\\(\\bar\\Sigma^0\\), S021"]⟩,
  ⟨"F", 42, 97, ["42", "\\(\\Sigma^-\\), S020"]⟩,
  ⟨"F", 43, 98, ["43", "\\(\\bar\\Sigma^+\\), S020"]⟩,
  ⟨"F", 44, 99, ["44", "\\(\\Xi^0\\), S023"]⟩,
  ⟨"F", 45, 100, ["45", "\\(\\bar\\Xi^0\\), S023"]⟩,
  ⟨"F", 46, 101, ["46", "\\(\\Xi^-\\), S022"]⟩,
  ⟨"F", 47, 102, ["47", "\\(\\bar\\Xi^+\\), S022"]⟩,
  ⟨"F", 48, 103, ["48", "\\(\\Omega^-\\), S024"]⟩,
  ⟨"F", 49, 104, ["49", "\\(\\bar\\Omega^+\\), S024"]⟩,
  ⟨"F", 50, 105, ["50", "\\(\\Delta^-\\), B033"]⟩,
  ⟨"F", 51, 106, ["51", "\\(\\bar\\Delta^+\\), B033"]⟩,
  ⟨"F", 52, 107, ["52", "\\(\\Delta^0\\), B033"]⟩,
  ⟨"F", 53, 108, ["53", "\\(\\bar\\Delta^0\\), B033"]⟩,
  ⟨"F", 54, 109, ["54", "\\(\\Delta^+\\), B033"]⟩,
  ⟨"F", 55, 110, ["55", "\\(\\bar\\Delta^-\\), B033"]⟩,
  ⟨"F", 56, 111, ["56", "\\(\\Delta^{++}\\), B033"]⟩,
  ⟨"F", 57, 112, ["57", "\\(\\bar\\Delta^{--}\\), B033"]⟩,
  ⟨"F", 58, 113, ["58", "\\(\\Lambda_c^+\\), S033"]⟩,
  ⟨"F", 59, 114, ["59", "\\(\\bar\\Lambda_c^-\\), S033"]⟩,
  ⟨"F", 60, 115, ["60", "\\(\\Sigma_c^0\\), B104"]⟩,
  ⟨"F", 61, 116, ["61", "\\(\\bar\\Sigma_c^0\\), B104"]⟩,
  ⟨"F", 62, 117, ["62", "\\(\\Sigma_c^+\\), B104"]⟩,
  ⟨"F", 63, 118, ["63", "\\(\\bar\\Sigma_c^-\\), B104"]⟩,
  ⟨"F", 64, 119, ["64", "\\(\\Sigma_c^{++}\\), B104"]⟩,
  ⟨"F", 65, 120, ["65", "\\(\\bar\\Sigma_c^{--}\\), B104"]⟩,
  ⟨"F", 66, 121, ["66", "\\(\\Xi_c^0\\), S048"]⟩,
  ⟨"F", 67, 122, ["67", "\\(\\bar\\Xi_c^0\\), S048"]⟩,
  ⟨"F", 68, 123, ["68", "\\(\\Omega_c^0\\), S047"]⟩,
  ⟨"F", 69, 124, ["69", "\\(\\bar\\Omega_c^0\\), S047"]⟩,
  ⟨"F", 70, 125, ["70", "\\(\\Xi_{cc}^{++}\\), S068"]⟩,
  ⟨"F", 71, 126, ["71", "\\(\\bar\\Xi_{cc}^{--}\\), S068"]⟩,
  ⟨"F", 72, 127, ["72", "\\(\\Lambda_b^0\\), S040"]⟩,
  ⟨"F", 73, 128, ["73", "\\(\\bar\\Lambda_b^0\\), S040"]⟩,
  ⟨"F", 74, 129, ["74", "\\(\\Sigma_b^-\\), S026"]⟩,
  ⟨"F", 75, 130, ["75", "\\(\\bar\\Sigma_b^+\\), S026"]⟩,
  ⟨"F", 76, 131, ["76", "\\(\\Sigma_b^0\\), S026"]⟩,
  ⟨"F", 77, 132, ["77", "\\(\\bar\\Sigma_b^0\\), S026"]⟩,
  ⟨"F", 78, 133, ["78", "\\(\\Sigma_b^+\\), S026"]⟩,
  ⟨"F", 79, 134, ["79", "\\(\\bar\\Sigma_b^-\\), S026"]⟩,
  ⟨"F", 80, 135, ["80", "\\(\\pi^+\\), S008"]⟩
]

def targetRows_3 : List TRow := [
  ⟨"F", 81, 136, ["81", "\\(\\pi^-\\), S008"]⟩,
  ⟨"F", 82, 137, ["82", "\\(\\pi^0\\), S009"]⟩,
  ⟨"F", 83, 138, ["83", "\\(K^+\\), S010"]⟩,
  ⟨"F", 84, 139, ["84", "\\(K^-\\), S010"]⟩,
  ⟨"F", 85, 140, ["85", "\\(K^0\\), S011"]⟩,
  ⟨"F", 86, 141, ["86", "\\(\\bar K^0\\), S011"]⟩,
  ⟨"F", 87, 142, ["87", "\\(K_S^0\\), S012"]⟩,
  ⟨"F", 88, 143, ["88", "\\(K_L^0\\), S013"]⟩,
  ⟨"F", 89, 144, ["89", "\\(\\eta\\), S014"]⟩,
  ⟨"F", 90, 145, ["90", "\\(D^+\\), S031"]⟩,
  ⟨"F", 91, 146, ["91", "\\(D^-\\), S031"]⟩,
  ⟨"F", 92, 147, ["92", "\\(D^0\\), S032"]⟩,
  ⟨"F", 93, 148, ["93", "\\(\\bar D^0\\), S032"]⟩,
  ⟨"F", 94, 149, ["94", "\\(D_s^+\\), S034"]⟩,
  ⟨"F", 95, 150, ["95", "\\(D_s^-\\), S034"]⟩,
  ⟨"F", 96, 151, ["96", "\\(B^+\\), S041"]⟩,
  ⟨"F", 97, 152, ["97", "\\(B^-\\), S041"]⟩,
  ⟨"F", 98, 153, ["98", "\\(B_d^0\\), S042"]⟩,
  ⟨"F", 99, 154, ["99", "\\(\\bar B_d^0\\), S042"]⟩,
  ⟨"F", 100, 155, ["100", "\\(B_s^0\\), S086"]⟩,
  ⟨"F", 101, 156, ["101", "\\(\\bar B_s^0\\), S086"]⟩,
  ⟨"F", 102, 157, ["102", "\\(B_c^+\\), S091"]⟩,
  ⟨"F", 103, 158, ["103", "\\(B_c^-\\), S091"]⟩,
  ⟨"F", 104, 159, ["104", "\\(J/\\psi\\), M070"]⟩,
  ⟨"F", 105, 160, ["105", "\\(\\Upsilon(1S)\\), M049"]⟩,
  ⟨"F", 106, 161, ["106", "\\(P_c(4312)^+\\), B185"]⟩,
  ⟨"F", 107, 162, ["107", "\\(Z_c(3900)^+\\), M210"]⟩,
  ⟨"F", 108, 163, ["108", "\\(T_{cc}^+\\), M265"]⟩,
  ⟨"F", 109, 164, ["109", "\\(\\Xi_{cc}^+\\), S065"]⟩,
  ⟨"F", 110, 165, ["110", "\\(\\bar\\Xi_{cc}^-\\), S065"]⟩,
  ⟨"S", 1, 49, ["1", "\\(e^-\\)", "S003", "1/2"]⟩,
  ⟨"S", 2, 50, ["2", "\\(e^+\\)", "S003", "1/2"]⟩,
  ⟨"S", 3, 51, ["3", "\\(\\mu^-\\)", "S004", "1/2"]⟩,
  ⟨"S", 4, 52, ["4", "\\(\\mu^+\\)", "S004", "1/2"]⟩,
  ⟨"S", 5, 53, ["5", "\\(\\tau^-\\)", "S035", "1/2"]⟩,
  ⟨"S", 6, 54, ["6", "\\(\\tau^+\\)", "S035", "1/2"]⟩,
  ⟨"S", 7, 55, ["7", "\\(\\nu_e\\)", "S001", "1/2"]⟩,
  ⟨"S", 8, 56, ["8", "\\(\\bar\\nu_e\\)", "S001", "1/2"]⟩,
  ⟨"S", 9, 57, ["9", "\\(\\nu_\\mu\\)", "S002", "1/2"]⟩,
  ⟨"S", 10, 58, ["10", "\\(\\bar\\nu_\\mu\\)", "S002", "1/2"]⟩,
  ⟨"S", 11, 59, ["11", "\\(\\nu_\\tau\\)", "S036", "1/2"]⟩,
  ⟨"S", 12, 60, ["12", "\\(\\bar\\nu_\\tau\\)", "S036", "1/2"]⟩,
  ⟨"S", 13, 61, ["13", "\\(d\\)", "Q001", "1/2"]⟩,
  ⟨"S", 14, 62, ["14", "\\(\\bar d\\)", "Q001", "1/2"]⟩,
  ⟨"S", 15, 63, ["15", "\\(u\\)", "Q002", "1/2"]⟩,
  ⟨"S", 16, 64, ["16", "\\(\\bar u\\)", "Q002", "1/2"]⟩,
  ⟨"S", 17, 65, ["17", "\\(s\\)", "Q003", "1/2"]⟩,
  ⟨"S", 18, 66, ["18", "\\(\\bar s\\)", "Q003", "1/2"]⟩,
  ⟨"S", 19, 67, ["19", "\\(c\\)", "Q004", "1/2"]⟩,
  ⟨"S", 20, 68, ["20", "\\(\\bar c\\)", "Q004", "1/2"]⟩,
  ⟨"S", 21, 69, ["21", "\\(b\\)", "Q005", "1/2"]⟩,
  ⟨"S", 22, 70, ["22", "\\(\\bar b\\)", "Q005", "1/2"]⟩,
  ⟨"S", 23, 71, ["23", "\\(t\\)", "Q007", "1/2"]⟩,
  ⟨"S", 24, 72, ["24", "\\(\\bar t\\)", "Q007", "1/2"]⟩,
  ⟨"S", 25, 73, ["25", "Joint light-quark entry", "Q123", "·"]⟩,
  ⟨"S", 26, 74, ["26", "\\(\\gamma\\)", "S000", "1"]⟩,
  ⟨"S", 27, 75, ["27", "\\(g\\)", "G021", "1"]⟩,
  ⟨"S", 28, 76, ["28", "\\(W^+\\)", "S043", "1"]⟩,
  ⟨"S", 29, 77, ["29", "\\(W^-\\)", "S043", "1"]⟩,
  ⟨"S", 30, 78, ["30", "\\(Z^0\\)", "S044", "1"]⟩,
  ⟨"S", 31, 79, ["31", "\\(H\\)", "S126", "0"]⟩,
  ⟨"S", 32, 80, ["32", "\\(p\\)", "S016", "1/2"]⟩,
  ⟨"S", 33, 81, ["33", "\\(\\bar p\\)", "S016", "1/2"]⟩,
  ⟨"S", 34, 82, ["34", "\\(n\\)", "S017", "1/2"]⟩,
  ⟨"S", 35, 83, ["35", "\\(\\bar n\\)", "S017", "1/2"]⟩,
  ⟨"S", 36, 84, ["36", "\\(\\Lambda^0\\)", "S018", "1/2"]⟩,
  ⟨"S", 37, 85, ["37", "\\(\\bar\\Lambda^0\\)", "S018", "1/2"]⟩,
  ⟨"S", 38, 86, ["38", "\\(\\Sigma^+\\)", "S019", "1/2"]⟩,
  ⟨"S", 39, 87, ["39", "\\(\\bar\\Sigma^-\\)", "S019", "1/2"]⟩,
  ⟨"S", 40, 88, ["40", "\\(\\Sigma^0\\)", "S021", "1/2"]⟩,
  ⟨"S", 41, 89, ["41", "\\(\\bar\\Sigma^0\\)", "S021", "1/2"]⟩,
  ⟨"S", 42, 90, ["42", "\\(\\Sigma^-\\)", "S020", "1/2"]⟩,
  ⟨"S", 43, 91, ["43", "\\(\\bar\\Sigma^+\\)", "S020", "1/2"]⟩,
  ⟨"S", 44, 92, ["44", "\\(\\Xi^0\\)", "S023", "1/2"]⟩,
  ⟨"S", 45, 93, ["45", "\\(\\bar\\Xi^0\\)", "S023", "1/2"]⟩,
  ⟨"S", 46, 94, ["46", "\\(\\Xi^-\\)", "S022", "1/2"]⟩,
  ⟨"S", 47, 95, ["47", "\\(\\bar\\Xi^+\\)", "S022", "1/2"]⟩,
  ⟨"S", 48, 96, ["48", "\\(\\Omega^-\\)", "S024", "3/2"]⟩,
  ⟨"S", 49, 97, ["49", "\\(\\bar\\Omega^+\\)", "S024", "3/2"]⟩,
  ⟨"S", 50, 98, ["50", "\\(\\Delta(1232)^-\\)", "B033", "3/2"]⟩,
  ⟨"S", 51, 99, ["51", "\\(\\bar\\Delta(1232)^+\\)", "B033", "3/2"]⟩,
  ⟨"S", 52, 100, ["52", "\\(\\Delta(1232)^0\\)", "B033", "3/2"]⟩,
  ⟨"S", 53, 101, ["53", "\\(\\bar\\Delta(1232)^0\\)", "B033", "3/2"]⟩,
  ⟨"S", 54, 102, ["54", "\\(\\Delta(1232)^+\\)", "B033", "3/2"]⟩,
  ⟨"S", 55, 103, ["55", "\\(\\bar\\Delta(1232)^-\\)", "B033", "3/2"]⟩,
  ⟨"S", 56, 104, ["56", "\\(\\Delta(1232)^{++}\\)", "B033", "3/2"]⟩,
  ⟨"S", 57, 105, ["57", "\\(\\bar\\Delta(1232)^{--}\\)", "B033", "3/2"]⟩,
  ⟨"S", 58, 106, ["58", "\\(\\Lambda_c^+\\)", "S033", "1/2"]⟩,
  ⟨"S", 59, 107, ["59", "\\(\\bar\\Lambda_c^-\\)", "S033", "1/2"]⟩,
  ⟨"S", 60, 108, ["60", "\\(\\Sigma_c(2455)^0\\)", "B104", "1/2"]⟩,
  ⟨"S", 61, 109, ["61", "\\(\\bar\\Sigma_c(2455)^0\\)", "B104", "1/2"]⟩,
  ⟨"S", 62, 110, ["62", "\\(\\Sigma_c(2455)^+\\)", "B104", "1/2"]⟩,
  ⟨"S", 63, 111, ["63", "\\(\\bar\\Sigma_c(2455)^-\\)", "B104", "1/2"]⟩,
  ⟨"S", 64, 112, ["64", "\\(\\Sigma_c(2455)^{++}\\)", "B104", "1/2"]⟩,
  ⟨"S", 65, 113, ["65", "\\(\\bar\\Sigma_c(2455)^{--}\\)", "B104", "1/2"]⟩,
  ⟨"S", 66, 114, ["66", "\\(\\Xi_c^0\\)", "S048", "1/2"]⟩,
  ⟨"S", 67, 115, ["67", "\\(\\bar\\Xi_c^0\\)", "S048", "1/2"]⟩,
  ⟨"S", 68, 116, ["68", "\\(\\Omega_c^0\\)", "S047", "1/2"]⟩,
  ⟨"S", 69, 117, ["69", "\\(\\bar\\Omega_c^0\\)", "S047", "1/2"]⟩,
  ⟨"S", 70, 118, ["70", "\\(\\Xi_{cc}^{++}\\)", "S068", "?"]⟩
]

def targetRows_4 : List TRow := [
  ⟨"S", 71, 119, ["71", "\\(\\bar\\Xi_{cc}^{--}\\)", "S068", "?"]⟩,
  ⟨"S", 72, 120, ["72", "\\(\\Lambda_b^0\\)", "S040", "1/2"]⟩,
  ⟨"S", 73, 121, ["73", "\\(\\bar\\Lambda_b^0\\)", "S040", "1/2"]⟩,
  ⟨"S", 74, 122, ["74", "\\(\\Sigma_b^-\\)", "S026", "1/2"]⟩,
  ⟨"S", 75, 123, ["75", "\\(\\bar\\Sigma_b^+\\)", "S026", "1/2"]⟩,
  ⟨"S", 76, 124, ["76", "\\(\\Sigma_b^0\\)", "S026", "1/2"]⟩,
  ⟨"S", 77, 125, ["77", "\\(\\bar\\Sigma_b^0\\)", "S026", "1/2"]⟩,
  ⟨"S", 78, 126, ["78", "\\(\\Sigma_b^+\\)", "S026", "1/2"]⟩,
  ⟨"S", 79, 127, ["79", "\\(\\bar\\Sigma_b^-\\)", "S026", "1/2"]⟩,
  ⟨"S", 80, 128, ["80", "\\(\\pi^+\\)", "S008", "0"]⟩,
  ⟨"S", 81, 129, ["81", "\\(\\pi^-\\)", "S008", "0"]⟩,
  ⟨"S", 82, 130, ["82", "\\(\\pi^0\\)", "S009", "0"]⟩,
  ⟨"S", 83, 131, ["83", "\\(K^+\\)", "S010", "0"]⟩,
  ⟨"S", 84, 132, ["84", "\\(K^-\\)", "S010", "0"]⟩,
  ⟨"S", 85, 133, ["85", "\\(K^0\\)", "S011", "0"]⟩,
  ⟨"S", 86, 134, ["86", "\\(\\bar K^0\\)", "S011", "0"]⟩,
  ⟨"S", 87, 135, ["87", "\\(K_S^0\\)", "S012", "0"]⟩,
  ⟨"S", 88, 136, ["88", "\\(K_L^0\\)", "S013", "0"]⟩,
  ⟨"S", 89, 137, ["89", "\\(\\eta\\)", "S014", "0"]⟩,
  ⟨"S", 90, 138, ["90", "\\(D^+\\)", "S031", "0"]⟩,
  ⟨"S", 91, 139, ["91", "\\(D^-\\)", "S031", "0"]⟩,
  ⟨"S", 92, 140, ["92", "\\(D^0\\)", "S032", "0"]⟩,
  ⟨"S", 93, 141, ["93", "\\(\\bar D^0\\)", "S032", "0"]⟩,
  ⟨"S", 94, 142, ["94", "\\(D_s^+\\)", "S034", "0"]⟩,
  ⟨"S", 95, 143, ["95", "\\(D_s^-\\)", "S034", "0"]⟩,
  ⟨"S", 96, 144, ["96", "\\(B^+\\)", "S041", "0"]⟩,
  ⟨"S", 97, 145, ["97", "\\(B^-\\)", "S041", "0"]⟩,
  ⟨"S", 98, 146, ["98", "\\(B^0\\)", "S042", "0"]⟩,
  ⟨"S", 99, 147, ["99", "\\(\\bar B^0\\)", "S042", "0"]⟩,
  ⟨"S", 100, 148, ["100", "\\(B_s^0\\)", "S086", "0"]⟩,
  ⟨"S", 101, 149, ["101", "\\(\\bar B_s^0\\)", "S086", "0"]⟩,
  ⟨"S", 102, 150, ["102", "\\(B_c^+\\)", "S091", "0"]⟩,
  ⟨"S", 103, 151, ["103", "\\(B_c^-\\)", "S091", "0"]⟩,
  ⟨"S", 104, 152, ["104", "\\(J/\\psi(1S)\\)", "M070", "1"]⟩,
  ⟨"S", 105, 153, ["105", "\\(\\Upsilon(1S)\\)", "M049", "1"]⟩,
  ⟨"S", 106, 154, ["106", "\\(P_c(4312)^+\\)", "B185", "?"]⟩,
  ⟨"S", 107, 155, ["107", "\\(Z_c(3900)^+\\)", "M210", "1"]⟩,
  ⟨"S", 108, 156, ["108", "\\(T_{cc}^+\\)", "M265", "?"]⟩,
  ⟨"S", 109, 157, ["109", "\\(\\Xi_{cc}^+\\)", "S065", "?"]⟩,
  ⟨"S", 110, 158, ["110", "\\(\\bar\\Xi_{cc}^-\\)", "S065", "?"]⟩,
  ⟨"I", 1, 57, ["1 \\(e^-\\)", "0.51099895069(16), S003M AC"]⟩,
  ⟨"I", 2, 58, ["2 \\(e^+\\)", "0.51099895069(16), S003M AC"]⟩,
  ⟨"I", 3, 59, ["3 \\(\\mu^-\\)", "105.6583755(23), S004M AC"]⟩,
  ⟨"I", 4, 60, ["4 \\(\\mu^+\\)", "105.6583755(23), S004M AC"]⟩,
  ⟨"I", 5, 61, ["5 \\(\\tau^-\\)", "1776.93(9), S035M AC"]⟩,
  ⟨"I", 6, 62, ["6 \\(\\tau^+\\)", "1776.93(9), S035M AC"]⟩,
  ⟨"I", 7, 63, ["7 \\(\\nu_e\\)", "Blank, S001"]⟩,
  ⟨"I", 8, 64, ["8 \\(\\bar\\nu_e\\)", "Blank, S001"]⟩,
  ⟨"I", 9, 65, ["9 \\(\\nu_\\mu\\)", "Blank, S002"]⟩,
  ⟨"I", 10, 66, ["10 \\(\\bar\\nu_\\mu\\)", "Blank, S002"]⟩,
  ⟨"I", 11, 67, ["11 \\(\\nu_\\tau\\)", "Blank, S036"]⟩,
  ⟨"I", 12, 68, ["12 \\(\\bar\\nu_\\tau\\)", "Blank, S036"]⟩,
  ⟨"I", 13, 69, ["13 \\(d\\)", "4.70(7), Q001M V"]⟩,
  ⟨"I", 14, 70, ["14 \\(\\bar d\\)", "4.70(7), Q001M V"]⟩,
  ⟨"I", 15, 71, ["15 \\(u\\)", "2.16(7), Q002M V"]⟩,
  ⟨"I", 16, 72, ["16 \\(\\bar u\\)", "2.16(7), Q002M V"]⟩,
  ⟨"I", 17, 73, ["17 \\(s\\)", "92.9(7), Q003M V"]⟩,
  ⟨"I", 18, 74, ["18 \\(\\bar s\\)", "92.9(7), Q003M V"]⟩,
  ⟨"I", 19, 75, ["19 \\(c\\)", "1.2729(45) GeV, Q004M V"]⟩,
  ⟨"I", 20, 76, ["20 \\(\\bar c\\)", "1.2729(45) GeV, Q004M V"]⟩,
  ⟨"I", 21, 77, ["21 \\(b\\)", "4.186(6) GeV, Q005M V"]⟩,
  ⟨"I", 22, 78, ["22 \\(\\bar b\\)", "4.186(6) GeV, Q005M V"]⟩,
  ⟨"I", 23, 79, ["23 \\(t\\)", "172.60(27) GeV, Q007TP AC"]⟩,
  ⟨"I", 24, 80, ["24 \\(\\bar t\\)", "172.60(27) GeV, Q007TP AC"]⟩,
  ⟨"I", 25, 81, ["25 joint \\(u,d,s\\) entry", "2.16(7), Q123UM V"]⟩,
  ⟨"I", 26, 82, ["26 photon", "\\(<10^{-18}\\) eV, S000M L"]⟩,
  ⟨"I", 27, 83, ["27 gluon", "Blank, G021"]⟩,
  ⟨"I", 28, 84, ["28 \\(W^+\\)", "80.3625(77) GeV, S043M V"]⟩,
  ⟨"I", 29, 85, ["29 \\(W^-\\)", "80.3625(77) GeV, S043M V"]⟩,
  ⟨"I", 30, 86, ["30 \\(Z^0\\)", "91.1879(20) GeV, S044M AC"]⟩,
  ⟨"I", 31, 87, ["31 Higgs", "125.13(11) GeV, S126M AC"]⟩,
  ⟨"I", 32, 88, ["32 \\(p\\)", "938.27208943(29), S016M V"]⟩,
  ⟨"I", 33, 89, ["33 \\(\\bar p\\)", "938.27208943(29), S016M V"]⟩,
  ⟨"I", 34, 90, ["34 \\(n\\)", "939.5654219(5), S017M AC"]⟩,
  ⟨"I", 35, 91, ["35 \\(\\bar n\\)", "939.5654219(5), S017M AC"]⟩,
  ⟨"I", 36, 92, ["36 \\(\\Lambda^0\\)", "1115.683(6), S018M FC"]⟩,
  ⟨"I", 37, 93, ["37 \\(\\bar\\Lambda^0\\)", "1115.683(6), S018M FC"]⟩,
  ⟨"I", 38, 94, ["38 \\(\\Sigma^+\\)", "1189.37(7), S019M FC"]⟩,
  ⟨"I", 39, 95, ["39 \\(\\bar\\Sigma^-\\)", "1189.37(7), S019M FC"]⟩,
  ⟨"I", 40, 96, ["40 \\(\\Sigma^0\\)", "1192.642(24), S021M FC"]⟩,
  ⟨"I", 41, 97, ["41 \\(\\bar\\Sigma^0\\)", "1192.642(24), S021M FC"]⟩,
  ⟨"I", 42, 98, ["42 \\(\\Sigma^-\\)", "1197.449(29), S020M FC"]⟩,
  ⟨"I", 43, 99, ["43 \\(\\bar\\Sigma^+\\)", "1197.449(29), S020M FC"]⟩,
  ⟨"I", 44, 100, ["44 \\(\\Xi^0\\)", "1314.86(20), S023M FC"]⟩,
  ⟨"I", 45, 101, ["45 \\(\\bar\\Xi^0\\)", "1314.86(20), S023M FC"]⟩,
  ⟨"I", 46, 102, ["46 \\(\\Xi^-\\)", "1321.71(7), S022M FC"]⟩,
  ⟨"I", 47, 103, ["47 \\(\\bar\\Xi^+\\)", "1321.71(7), S022M FC"]⟩,
  ⟨"I", 48, 104, ["48 \\(\\Omega^-\\)", "1672.45(29), S024M FC"]⟩,
  ⟨"I", 49, 105, ["49 \\(\\bar\\Omega^+\\)", "1672.45(29), S024M FC"]⟩,
  ⟨"I", 50, 106, ["50 \\(\\Delta^-\\)", "1230–1232–1234, B033M E"]⟩,
  ⟨"I", 51, 107, ["51 \\(\\bar\\Delta^+\\)", "Same B033M E range"]⟩,
  ⟨"I", 52, 108, ["52 \\(\\Delta^0\\)", "Same B033M E range"]⟩,
  ⟨"I", 53, 109, ["53 \\(\\bar\\Delta^0\\)", "Same B033M E range"]⟩,
  ⟨"I", 54, 110, ["54 \\(\\Delta^+\\)", "Same B033M E range"]⟩,
  ⟨"I", 55, 111, ["55 \\(\\bar\\Delta^-\\)", "Same B033M E range"]⟩,
  ⟨"I", 56, 112, ["56 \\(\\Delta^{++}\\)", "Same B033M E range"]⟩,
  ⟨"I", 57, 113, ["57 \\(\\bar\\Delta^{--}\\)", "Same B033M E range"]⟩,
  ⟨"I", 58, 114, ["58 \\(\\Lambda_c^+\\)", "2286.46(14), S033M FC"]⟩,
  ⟨"I", 59, 115, ["59 \\(\\bar\\Lambda_c^-\\)", "2286.46(14), S033M FC"]⟩,
  ⟨"I", 60, 116, ["60 \\(\\Sigma_c^0\\)", "2453.97(14), B104M++ FC"]⟩
]

def targetRows_5 : List TRow := [
  ⟨"I", 61, 117, ["61 \\(\\bar\\Sigma_c^0\\)", "Same B104M++ FC"]⟩,
  ⟨"I", 62, 118, ["62 \\(\\Sigma_c^+\\)", "Same B104M++ FC"]⟩,
  ⟨"I", 63, 119, ["63 \\(\\bar\\Sigma_c^-\\)", "Same B104M++ FC"]⟩,
  ⟨"I", 64, 120, ["64 \\(\\Sigma_c^{++}\\)", "2453.97(14), B104M++ FC"]⟩,
  ⟨"I", 65, 121, ["65 \\(\\bar\\Sigma_c^{--}\\)", "Same B104M++ FC"]⟩,
  ⟨"I", 66, 122, ["66 \\(\\Xi_c^0\\)", "2470.50(25), S048M FC"]⟩,
  ⟨"I", 67, 123, ["67 \\(\\bar\\Xi_c^0\\)", "2470.50(25), S048M FC"]⟩,
  ⟨"I", 68, 124, ["68 \\(\\Omega_c^0\\)", "2695.3(4), S047M FC"]⟩,
  ⟨"I", 69, 125, ["69 \\(\\bar\\Omega_c^0\\)", "2695.3(4), S047M FC"]⟩,
  ⟨"I", 70, 126, ["70 \\(\\Xi_{cc}^{++}\\)", "3621.6(4), S068M AC"]⟩,
  ⟨"I", 71, 127, ["71 \\(\\bar\\Xi_{cc}^{--}\\)", "3621.6(4), S068M AC"]⟩,
  ⟨"I", 72, 128, ["72 \\(\\Lambda_b^0\\)", "5619.57(16), S040M AC"]⟩,
  ⟨"I", 73, 129, ["73 \\(\\bar\\Lambda_b^0\\)", "5619.57(16), S040M AC"]⟩,
  ⟨"I", 74, 130, ["74 \\(\\Sigma_b^-\\)", "5810.56(25), S026M+ AC"]⟩,
  ⟨"I", 75, 131, ["75 \\(\\bar\\Sigma_b^+\\)", "Same S026M+ AC"]⟩,
  ⟨"I", 76, 132, ["76 \\(\\Sigma_b^0\\)", "Same S026M+ AC"]⟩,
  ⟨"I", 77, 133, ["77 \\(\\bar\\Sigma_b^0\\)", "Same S026M+ AC"]⟩,
  ⟨"I", 78, 134, ["78 \\(\\Sigma_b^+\\)", "5810.56(25), S026M+ AC"]⟩,
  ⟨"I", 79, 135, ["79 \\(\\bar\\Sigma_b^-\\)", "Same S026M+ AC"]⟩,
  ⟨"I", 80, 136, ["80 \\(\\pi^+\\)", "139.57039(18), S008M FC"]⟩,
  ⟨"I", 81, 137, ["81 \\(\\pi^-\\)", "139.57039(18), S008M FC"]⟩,
  ⟨"I", 82, 138, ["82 \\(\\pi^0\\)", "134.9768(5), S009M FC"]⟩,
  ⟨"I", 83, 139, ["83 \\(K^+\\)", "493.677(15), S010M FC"]⟩,
  ⟨"I", 84, 140, ["84 \\(K^-\\)", "493.677(15), S010M FC"]⟩,
  ⟨"I", 85, 141, ["85 \\(K^0\\)", "497.611(13), S011M FC"]⟩,
  ⟨"I", 86, 142, ["86 \\(\\bar K^0\\)", "497.611(13), S011M FC"]⟩,
  ⟨"I", 87, 143, ["87 \\(K_S\\)", "Blank, S012"]⟩,
  ⟨"I", 88, 144, ["88 \\(K_L\\)", "Blank, S013"]⟩,
  ⟨"I", 89, 145, ["89 \\(\\eta\\)", "547.862(17), S014M AC"]⟩,
  ⟨"I", 90, 146, ["90 \\(D^+\\)", "1869.66(5), S031M FC"]⟩,
  ⟨"I", 91, 147, ["91 \\(D^-\\)", "1869.66(5), S031M FC"]⟩,
  ⟨"I", 92, 148, ["92 \\(D^0\\)", "1864.84(4), S032M FC"]⟩,
  ⟨"I", 93, 149, ["93 \\(\\bar D^0\\)", "1864.84(4), S032M FC"]⟩,
  ⟨"I", 94, 150, ["94 \\(D_s^+\\)", "1968.35(7), S034M FC"]⟩,
  ⟨"I", 95, 151, ["95 \\(D_s^-\\)", "1968.35(7), S034M FC"]⟩,
  ⟨"I", 96, 152, ["96 \\(B^+\\)", "5279.41(7), S041M FC"]⟩,
  ⟨"I", 97, 153, ["97 \\(B^-\\)", "5279.41(7), S041M FC"]⟩,
  ⟨"I", 98, 154, ["98 \\(B^0\\)", "5279.72(8), S042M FC"]⟩,
  ⟨"I", 99, 155, ["99 \\(\\bar B^0\\)", "5279.72(8), S042M FC"]⟩,
  ⟨"I", 100, 156, ["100 \\(B_s^0\\)", "5366.93(10), S086M FC"]⟩,
  ⟨"I", 101, 157, ["101 \\(\\bar B_s^0\\)", "5366.93(10), S086M FC"]⟩,
  ⟨"I", 102, 158, ["102 \\(B_c^+\\)", "6274.47(32), S091M AC"]⟩,
  ⟨"I", 103, 159, ["103 \\(B_c^-\\)", "6274.47(32), S091M AC"]⟩,
  ⟨"I", 104, 160, ["104 \\(J/\\psi\\)", "3096.900(6), M070M AC"]⟩,
  ⟨"I", 105, 161, ["105 \\(\\Upsilon(1S)\\)", "9460.40(10), M049M AC"]⟩,
  ⟨"I", 106, 162, ["106 \\(P_c(4312)^+\\)", "\\(4311.9^{+7.0}_{-0.9}\\), B185M AC"]⟩,
  ⟨"I", 107, 163, ["107 \\(Z_c(3900)^+\\)", "3886.7(2.3), M210M AC"]⟩,
  ⟨"I", 108, 164, ["108 \\(T_{cc}^+\\)", "\\((3874.75\\pm0.10)-i(0.024^{+0.001}_{-0.007})\\), M265TMG V"]⟩,
  ⟨"I", 109, 165, ["109 \\(\\Xi_{cc}^+\\)", "3518.9(9), S065M AC"]⟩,
  ⟨"I", 110, 166, ["110 \\(\\bar\\Xi_{cc}^-\\)", "3518.9(9), S065M AC"]⟩,
  ⟨"G", 1, 48, ["9", "S003"]⟩,
  ⟨"G", 2, 49, ["10", "S003"]⟩,
  ⟨"G", 3, 50, ["11", "S004"]⟩,
  ⟨"G", 4, 51, ["12", "S004"]⟩,
  ⟨"G", 5, 52, ["13", "S035"]⟩,
  ⟨"G", 6, 53, ["14", "S035"]⟩,
  ⟨"G", 7, 54, ["15", "S001"]⟩,
  ⟨"G", 8, 55, ["16", "S001"]⟩,
  ⟨"G", 9, 56, ["17", "S002"]⟩,
  ⟨"G", 10, 57, ["18", "S002"]⟩,
  ⟨"G", 11, 58, ["19", "S036"]⟩,
  ⟨"G", 12, 59, ["20", "S036"]⟩,
  ⟨"G", 13, 60, ["21", "Q001"]⟩,
  ⟨"G", 14, 61, ["22", "Q001"]⟩,
  ⟨"G", 15, 62, ["23", "Q002"]⟩,
  ⟨"G", 16, 63, ["24", "Q002"]⟩,
  ⟨"G", 17, 64, ["25", "Q003"]⟩,
  ⟨"G", 18, 65, ["26", "Q003"]⟩,
  ⟨"G", 19, 66, ["27", "Q004"]⟩,
  ⟨"G", 20, 67, ["28", "Q004"]⟩,
  ⟨"G", 21, 68, ["29", "Q005"]⟩,
  ⟨"G", 22, 69, ["30", "Q005"]⟩,
  ⟨"G", 23, 70, ["31", "Q007"]⟩,
  ⟨"G", 24, 71, ["32", "Q007"]⟩,
  ⟨"G", 25, 72, ["33", "Q123"]⟩,
  ⟨"G", 26, 73, ["34", "S000"]⟩,
  ⟨"G", 27, 74, ["35", "G021"]⟩,
  ⟨"G", 28, 75, ["36", "S043"]⟩,
  ⟨"G", 29, 76, ["37", "S043"]⟩,
  ⟨"G", 30, 77, ["38", "S044"]⟩,
  ⟨"G", 31, 78, ["39", "S126"]⟩,
  ⟨"G", 32, 79, ["40", "S016"]⟩,
  ⟨"G", 33, 80, ["41", "S016"]⟩,
  ⟨"G", 34, 81, ["42", "S017"]⟩,
  ⟨"G", 35, 82, ["43", "S017"]⟩,
  ⟨"G", 36, 83, ["44", "S018"]⟩,
  ⟨"G", 37, 84, ["45", "S018"]⟩,
  ⟨"G", 38, 85, ["46", "S019"]⟩,
  ⟨"G", 39, 86, ["47", "S019"]⟩,
  ⟨"G", 40, 87, ["48", "S021"]⟩,
  ⟨"G", 41, 88, ["49", "S021"]⟩,
  ⟨"G", 42, 89, ["50", "S020"]⟩,
  ⟨"G", 43, 90, ["51", "S020"]⟩,
  ⟨"G", 44, 91, ["52", "S023"]⟩,
  ⟨"G", 45, 92, ["53", "S023"]⟩,
  ⟨"G", 46, 93, ["54", "S022"]⟩,
  ⟨"G", 47, 94, ["55", "S022"]⟩,
  ⟨"G", 48, 95, ["56", "S024"]⟩,
  ⟨"G", 49, 96, ["57", "S024"]⟩,
  ⟨"G", 50, 97, ["58", "B033"]⟩
]

def targetRows_6 : List TRow := [
  ⟨"G", 51, 98, ["59", "B033"]⟩,
  ⟨"G", 52, 99, ["60", "B033"]⟩,
  ⟨"G", 53, 100, ["61", "B033"]⟩,
  ⟨"G", 54, 101, ["62", "B033"]⟩,
  ⟨"G", 55, 102, ["63", "B033"]⟩,
  ⟨"G", 56, 103, ["64", "B033"]⟩,
  ⟨"G", 57, 104, ["65", "B033"]⟩,
  ⟨"G", 58, 105, ["66", "S033"]⟩,
  ⟨"G", 59, 106, ["67", "S033"]⟩,
  ⟨"G", 60, 107, ["68", "B104"]⟩,
  ⟨"G", 61, 108, ["69", "B104"]⟩,
  ⟨"G", 62, 109, ["70", "B104"]⟩,
  ⟨"G", 63, 110, ["71", "B104"]⟩,
  ⟨"G", 64, 111, ["72", "B104"]⟩,
  ⟨"G", 65, 112, ["73", "B104"]⟩,
  ⟨"G", 66, 113, ["74", "S048"]⟩,
  ⟨"G", 67, 114, ["75", "S048"]⟩,
  ⟨"G", 68, 115, ["76", "S047"]⟩,
  ⟨"G", 69, 116, ["77", "S047"]⟩,
  ⟨"G", 70, 117, ["78", "S068"]⟩,
  ⟨"G", 71, 118, ["79", "S068"]⟩,
  ⟨"G", 72, 119, ["80", "S040"]⟩,
  ⟨"G", 73, 120, ["81", "S040"]⟩,
  ⟨"G", 74, 121, ["82", "S026"]⟩,
  ⟨"G", 75, 122, ["83", "S026"]⟩,
  ⟨"G", 76, 123, ["84", "S026"]⟩,
  ⟨"G", 77, 124, ["85", "S026"]⟩,
  ⟨"G", 78, 125, ["86", "S026"]⟩,
  ⟨"G", 79, 126, ["87", "S026"]⟩,
  ⟨"G", 80, 127, ["88", "S008"]⟩,
  ⟨"G", 81, 128, ["89", "S008"]⟩,
  ⟨"G", 82, 129, ["90", "S009"]⟩,
  ⟨"G", 83, 130, ["91", "S010"]⟩,
  ⟨"G", 84, 131, ["92", "S010"]⟩,
  ⟨"G", 85, 132, ["93", "S011"]⟩,
  ⟨"G", 86, 133, ["94", "S011"]⟩,
  ⟨"G", 87, 134, ["95", "S012"]⟩,
  ⟨"G", 88, 135, ["96", "S013"]⟩,
  ⟨"G", 89, 136, ["97", "S014"]⟩,
  ⟨"G", 90, 137, ["98", "S031"]⟩,
  ⟨"G", 91, 138, ["99", "S031"]⟩,
  ⟨"G", 92, 139, ["100", "S032"]⟩,
  ⟨"G", 93, 140, ["101", "S032"]⟩,
  ⟨"G", 94, 141, ["102", "S034"]⟩,
  ⟨"G", 95, 142, ["103", "S034"]⟩,
  ⟨"G", 96, 143, ["104", "S041"]⟩,
  ⟨"G", 97, 144, ["105", "S041"]⟩,
  ⟨"G", 98, 145, ["106", "S042"]⟩,
  ⟨"G", 99, 146, ["107", "S042"]⟩,
  ⟨"G", 100, 147, ["108", "S086"]⟩,
  ⟨"G", 101, 148, ["109", "S086"]⟩,
  ⟨"G", 102, 149, ["110", "S091"]⟩,
  ⟨"G", 103, 150, ["111", "S091"]⟩,
  ⟨"G", 104, 151, ["112", "M070"]⟩,
  ⟨"G", 105, 152, ["113", "M049"]⟩,
  ⟨"G", 106, 153, ["114", "B185"]⟩,
  ⟨"G", 107, 154, ["115", "M210"]⟩,
  ⟨"G", 108, 155, ["116", "M265"]⟩,
  ⟨"G", 109, 156, ["117", "S065"]⟩,
  ⟨"G", 110, 157, ["118", "S065"]⟩,
  ⟨"E", 1, 57, ["S003", "\\(e^-\\)", "−1"]⟩,
  ⟨"E", 2, 58, ["S003", "\\(e^+\\)", "+1"]⟩,
  ⟨"E", 3, 59, ["S004", "\\(\\mu^-\\)", "−1"]⟩,
  ⟨"E", 4, 60, ["S004", "\\(\\mu^+\\)", "+1"]⟩,
  ⟨"E", 5, 61, ["S035", "\\(\\tau^-\\)", "−1"]⟩,
  ⟨"E", 6, 62, ["S035", "\\(\\tau^+\\)", "+1"]⟩,
  ⟨"E", 7, 63, ["S001", "\\(\\nu_e\\)", "0"]⟩,
  ⟨"E", 8, 64, ["S001", "\\(\\bar\\nu_e\\)", "0"]⟩,
  ⟨"E", 9, 65, ["S002", "\\(\\nu_\\mu\\)", "0"]⟩,
  ⟨"E", 10, 66, ["S002", "\\(\\bar\\nu_\\mu\\)", "0"]⟩,
  ⟨"E", 11, 67, ["S036", "\\(\\nu_\\tau\\)", "0"]⟩,
  ⟨"E", 12, 68, ["S036", "\\(\\bar\\nu_\\tau\\)", "0"]⟩,
  ⟨"E", 13, 69, ["Q001", "\\(d\\)", "−1/3"]⟩,
  ⟨"E", 14, 70, ["Q001", "\\(\\bar d\\)", "+1/3"]⟩,
  ⟨"E", 15, 71, ["Q002", "\\(u\\)", "+2/3"]⟩,
  ⟨"E", 16, 72, ["Q002", "\\(\\bar u\\)", "−2/3"]⟩,
  ⟨"E", 17, 73, ["Q003", "\\(s\\)", "−1/3"]⟩,
  ⟨"E", 18, 74, ["Q003", "\\(\\bar s\\)", "+1/3"]⟩,
  ⟨"E", 19, 75, ["Q004", "\\(c\\)", "+2/3"]⟩,
  ⟨"E", 20, 76, ["Q004", "\\(\\bar c\\)", "−2/3"]⟩,
  ⟨"E", 21, 77, ["Q005", "\\(b\\)", "−1/3"]⟩,
  ⟨"E", 22, 78, ["Q005", "\\(\\bar b\\)", "+1/3"]⟩,
  ⟨"E", 23, 79, ["Q007", "\\(t\\)", "+2/3"]⟩,
  ⟨"E", 24, 80, ["Q007", "\\(\\bar t\\)", "−2/3"]⟩,
  ⟨"E", 25, 81, ["Q123", "Joint \\(u,d,s\\) listing", "—"]⟩,
  ⟨"E", 26, 82, ["S000", "\\(\\gamma\\)", "0"]⟩,
  ⟨"E", 27, 83, ["G021", "Gluon", "0"]⟩,
  ⟨"E", 28, 84, ["S043", "\\(W^+\\)", "+1"]⟩,
  ⟨"E", 29, 85, ["S043", "\\(W^-\\)", "−1"]⟩,
  ⟨"E", 30, 86, ["S044", "\\(Z^0\\)", "0"]⟩,
  ⟨"E", 31, 87, ["S126", "Higgs", "0"]⟩,
  ⟨"E", 32, 88, ["S016", "\\(p\\)", "+1"]⟩,
  ⟨"E", 33, 89, ["S016", "\\(\\bar p\\)", "−1"]⟩,
  ⟨"E", 34, 90, ["S017", "\\(n\\)", "0"]⟩,
  ⟨"E", 35, 91, ["S017", "\\(\\bar n\\)", "0"]⟩,
  ⟨"E", 36, 92, ["S018", "\\(\\Lambda^0\\)", "0"]⟩,
  ⟨"E", 37, 93, ["S018", "\\(\\bar\\Lambda^0\\)", "0"]⟩,
  ⟨"E", 38, 94, ["S019", "\\(\\Sigma^+\\)", "+1"]⟩,
  ⟨"E", 39, 95, ["S019", "\\(\\bar\\Sigma^-\\)", "−1"]⟩,
  ⟨"E", 40, 96, ["S021", "\\(\\Sigma^0\\)", "0"]⟩
]

def targetRows_7 : List TRow := [
  ⟨"E", 41, 97, ["S021", "\\(\\bar\\Sigma^0\\)", "0"]⟩,
  ⟨"E", 42, 98, ["S020", "\\(\\Sigma^-\\)", "−1"]⟩,
  ⟨"E", 43, 99, ["S020", "\\(\\bar\\Sigma^+\\)", "+1"]⟩,
  ⟨"E", 44, 100, ["S023", "\\(\\Xi^0\\)", "0"]⟩,
  ⟨"E", 45, 101, ["S023", "\\(\\bar\\Xi^0\\)", "0"]⟩,
  ⟨"E", 46, 102, ["S022", "\\(\\Xi^-\\)", "−1"]⟩,
  ⟨"E", 47, 103, ["S022", "\\(\\bar\\Xi^+\\)", "+1"]⟩,
  ⟨"E", 48, 104, ["S024", "\\(\\Omega^-\\)", "−1"]⟩,
  ⟨"E", 49, 105, ["S024", "\\(\\bar\\Omega^+\\)", "+1"]⟩,
  ⟨"E", 50, 106, ["B033", "\\(\\Delta^-\\)", "−1"]⟩,
  ⟨"E", 51, 107, ["B033", "\\(\\bar\\Delta^+\\), partner of \\(\\Delta^-\\)", "+1"]⟩,
  ⟨"E", 52, 108, ["B033", "\\(\\Delta^0\\)", "0"]⟩,
  ⟨"E", 53, 109, ["B033", "\\(\\bar\\Delta^0\\)", "0"]⟩,
  ⟨"E", 54, 110, ["B033", "\\(\\Delta^+\\)", "+1"]⟩,
  ⟨"E", 55, 111, ["B033", "\\(\\bar\\Delta^-\\), partner of \\(\\Delta^+\\)", "−1"]⟩,
  ⟨"E", 56, 112, ["B033", "\\(\\Delta^{++}\\)", "+2"]⟩,
  ⟨"E", 57, 113, ["B033", "\\(\\bar\\Delta^{--}\\)", "−2"]⟩,
  ⟨"E", 58, 114, ["S033", "\\(\\Lambda_c^+\\)", "+1"]⟩,
  ⟨"E", 59, 115, ["S033", "\\(\\bar\\Lambda_c^-\\)", "−1"]⟩,
  ⟨"E", 60, 116, ["B104", "\\(\\Sigma_c(2455)^0\\)", "0"]⟩,
  ⟨"E", 61, 117, ["B104", "\\(\\bar\\Sigma_c(2455)^0\\)", "0"]⟩,
  ⟨"E", 62, 118, ["B104", "\\(\\Sigma_c(2455)^+\\)", "+1"]⟩,
  ⟨"E", 63, 119, ["B104", "\\(\\bar\\Sigma_c(2455)^-\\)", "−1"]⟩,
  ⟨"E", 64, 120, ["B104", "\\(\\Sigma_c(2455)^{++}\\)", "+2"]⟩,
  ⟨"E", 65, 121, ["B104", "\\(\\bar\\Sigma_c(2455)^{--}\\)", "−2"]⟩,
  ⟨"E", 66, 122, ["S048", "\\(\\Xi_c^0\\)", "0"]⟩,
  ⟨"E", 67, 123, ["S048", "\\(\\bar\\Xi_c^0\\)", "0"]⟩,
  ⟨"E", 68, 124, ["S047", "\\(\\Omega_c^0\\)", "0"]⟩,
  ⟨"E", 69, 125, ["S047", "\\(\\bar\\Omega_c^0\\)", "0"]⟩,
  ⟨"E", 70, 126, ["S068", "\\(\\Xi_{cc}^{++}\\)", "+2"]⟩,
  ⟨"E", 71, 127, ["S068", "Listed \\(\\Xi_{cc}^{--}\\)", "−2"]⟩,
  ⟨"E", 72, 128, ["S040", "\\(\\Lambda_b^0\\)", "0"]⟩,
  ⟨"E", 73, 129, ["S040", "\\(\\bar\\Lambda_b^0\\)", "0"]⟩,
  ⟨"E", 74, 130, ["S026", "\\(\\Sigma_b^-\\)", "−1"]⟩,
  ⟨"E", 75, 131, ["S026", "\\(\\bar\\Sigma_b^+\\), partner of \\(\\Sigma_b^-\\)", "+1"]⟩,
  ⟨"E", 76, 132, ["S026", "\\(\\Sigma_b^0\\)", "0"]⟩,
  ⟨"E", 77, 133, ["S026", "\\(\\bar\\Sigma_b^0\\)", "0"]⟩,
  ⟨"E", 78, 134, ["S026", "\\(\\Sigma_b^+\\)", "+1"]⟩,
  ⟨"E", 79, 135, ["S026", "\\(\\bar\\Sigma_b^-\\), partner of \\(\\Sigma_b^+\\)", "−1"]⟩,
  ⟨"E", 80, 136, ["S008", "\\(\\pi^+\\)", "+1"]⟩,
  ⟨"E", 81, 137, ["S008", "\\(\\pi^-\\)", "−1"]⟩,
  ⟨"E", 82, 138, ["S009", "\\(\\pi^0\\)", "0"]⟩,
  ⟨"E", 83, 139, ["S010", "\\(K^+\\)", "+1"]⟩,
  ⟨"E", 84, 140, ["S010", "\\(K^-\\)", "−1"]⟩,
  ⟨"E", 85, 141, ["S011", "\\(K^0\\)", "0"]⟩,
  ⟨"E", 86, 142, ["S011", "\\(\\bar K^0\\)", "0"]⟩,
  ⟨"E", 87, 143, ["S012", "\\(K_S^0\\)", "0"]⟩,
  ⟨"E", 88, 144, ["S013", "\\(K_L^0\\)", "0"]⟩,
  ⟨"E", 89, 145, ["S014", "\\(\\eta\\)", "0"]⟩,
  ⟨"E", 90, 146, ["S031", "\\(D^+\\)", "+1"]⟩,
  ⟨"E", 91, 147, ["S031", "\\(D^-\\)", "−1"]⟩,
  ⟨"E", 92, 148, ["S032", "\\(D^0\\)", "0"]⟩,
  ⟨"E", 93, 149, ["S032", "\\(\\bar D^0\\)", "0"]⟩,
  ⟨"E", 94, 150, ["S034", "\\(D_s^+\\)", "+1"]⟩,
  ⟨"E", 95, 151, ["S034", "\\(D_s^-\\)", "−1"]⟩,
  ⟨"E", 96, 152, ["S041", "\\(B^+\\)", "+1"]⟩,
  ⟨"E", 97, 153, ["S041", "\\(B^-\\)", "−1"]⟩,
  ⟨"E", 98, 154, ["S042", "\\(B^0\\)", "0"]⟩,
  ⟨"E", 99, 155, ["S042", "\\(\\bar B^0\\)", "0"]⟩,
  ⟨"E", 100, 156, ["S086", "\\(B_s^0\\)", "0"]⟩,
  ⟨"E", 101, 157, ["S086", "\\(\\bar B_s^0\\)", "0"]⟩,
  ⟨"E", 102, 158, ["S091", "\\(B_c^+\\)", "+1"]⟩,
  ⟨"E", 103, 159, ["S091", "\\(B_c^-\\)", "−1"]⟩,
  ⟨"E", 104, 160, ["M070", "\\(J/\\psi(1S)\\)", "0"]⟩,
  ⟨"E", 105, 161, ["M049", "\\(\\Upsilon(1S)\\)", "0"]⟩,
  ⟨"E", 106, 162, ["B185", "\\(P_c(4312)^+\\)", "+1"]⟩,
  ⟨"E", 107, 163, ["M210", "\\(T_{c\\bar c1}(3900)^+\\)", "+1"]⟩,
  ⟨"E", 108, 164, ["M265", "\\(T_{cc}(3875)^+\\)", "+1"]⟩,
  ⟨"E", 109, 165, ["S065", "Listed \\(\\Xi_{cc}^+\\)", "+1"]⟩,
  ⟨"E", 110, 166, ["S065", "Listed \\(\\bar\\Xi_{cc}^-\\)", "−1"]⟩,
  ⟨"T", 1, 54, ["1 \\(e^-\\) S003", "−1 R", "—", "— \\(e^-\\)", "½", "0.51099895069(16) A"]⟩,
  ⟨"T", 2, 55, ["2 \\(e^+\\) S003", "+1 R", "—", "— \\(e^+\\)", "½", "0.51099895069(16) A"]⟩,
  ⟨"T", 3, 56, ["3 \\(\\mu^-\\) S004", "−1 B", "—", "— \\(\\mu^-\\)", "½", "105.6583755(23) A"]⟩,
  ⟨"T", 4, 57, ["4 \\(\\mu^+\\) S004", "+1 R", "—", "— \\(\\mu^+\\)", "½", "105.6583755(23) A"]⟩,
  ⟨"T", 5, 58, ["5 \\(\\tau^-\\) S035", "−1 B", "—", "— \\(\\tau^-\\)", "½", "1776.93(9) A"]⟩,
  ⟨"T", 6, 59, ["6 \\(\\tau^+\\) S035", "+1 B", "—", "— \\(\\tau^+\\)", "½", "1776.93(9) A"]⟩,
  ⟨"T", 7, 60, ["7 \\(\\nu_e\\) S001", "0 R/B", "—", "— \\(e\\)", "½", "—"]⟩,
  ⟨"T", 8, 61, ["8 \\(\\bar\\nu_e\\) S001", "0 R/B", "—", "— \\(\\bar e\\)", "½", "—"]⟩,
  ⟨"T", 9, 62, ["9 \\(\\nu_\\mu\\) S002", "0 B", "—", "— \\(\\mu\\)", "½", "—"]⟩,
  ⟨"T", 10, 63, ["10 \\(\\bar\\nu_\\mu\\) S002", "0 B", "—", "— \\(\\bar\\mu\\)", "½", "—"]⟩,
  ⟨"T", 11, 64, ["11 \\(\\nu_\\tau\\) S036", "0 B", "—", "— \\(\\tau\\)", "½", "—"]⟩,
  ⟨"T", 12, 65, ["12 \\(\\bar\\nu_\\tau\\) S036", "0 I", "—", "— conjugate assignment", "½", "—"]⟩,
  ⟨"T", 13, 66, ["13 \\(d\\) Q001", "−⅓ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 14, 67, ["14 \\(\\bar d\\) Q001", "+⅓ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 15, 68, ["15 \\(u\\) Q002", "+⅔ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 16, 69, ["16 \\(\\bar u\\) Q002", "−⅔ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 17, 70, ["17 \\(s\\) Q003", "−⅓ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 18, 71, ["18 \\(\\bar s\\) Q003", "+⅓ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 19, 72, ["19 \\(c\\) Q004", "+⅔ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 20, 73, ["20 \\(\\bar c\\) Q004", "−⅔ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 21, 74, ["21 \\(b\\) Q005", "−⅓ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 22, 75, ["22 \\(\\bar b\\) Q005", "+⅓ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 23, 76, ["23 \\(t\\) Q007", "+⅔ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 24, 77, ["24 \\(\\bar t\\) Q007", "−⅔ I", "—", "—", "½", "—"]⟩,
  ⟨"T", 25, 78, ["25 joint light-quark entry Q123", "na", "na", "na", "na", "na"]⟩,
  ⟨"T", 26, 79, ["26 \\(\\gamma\\) S000", "0 R", "—", "—", "1, external circular", "\\(<10^{-18}\\) eV L"]⟩,
  ⟨"T", 27, 80, ["27 gluon G021", "0 I", "—", "—", "1", "—"]⟩,
  ⟨"T", 28, 81, ["28 \\(W^+\\) S043", "+1 B", "—", "—", "1", "80.3625(77) GeV V"]⟩,
  ⟨"T", 29, 82, ["29 \\(W^-\\) S043", "−1 B", "—", "—", "1", "80.3625(77) GeV V"]⟩,
  ⟨"T", 30, 83, ["30 \\(Z^0\\) S044", "0 B", "—", "—", "1", "91.1879(20) GeV A"]⟩
]

def targetRows_8 : List TRow := [
  ⟨"T", 31, 84, ["31 \\(H\\) S126", "0 B", "—", "—", "0, scalar", "125.13(11) GeV A"]⟩,
  ⟨"T", 32, 85, ["32 \\(p\\) S016", "+1 R", "—", "—", "½", "938.27208943(29) V"]⟩,
  ⟨"T", 33, 86, ["33 \\(\\bar p\\) S016", "−1 R", "—", "—", "½", "938.27208943(29) V"]⟩,
  ⟨"T", 34, 87, ["34 \\(n\\) S017", "0 R", "—", "—", "½, odd turn", "939.5654219(5) A"]⟩,
  ⟨"T", 35, 88, ["35 \\(\\bar n\\) S017", "0 B", "—", "—", "½", "939.5654219(5) A, copied¹"]⟩,
  ⟨"T", 36, 89, ["36 \\(\\Lambda^0\\) S018", "0 B", "—", "—", "½", "1115.683(6) F¹"]⟩,
  ⟨"T", 37, 90, ["37 \\(\\bar\\Lambda^0\\) S018", "0 B", "—", "—", "½", "1115.683(6) F¹"]⟩,
  ⟨"T", 38, 91, ["38 \\(\\Sigma^+\\) S019", "+1 B", "—", "—", "½", "1189.37(7) F"]⟩,
  ⟨"T", 39, 92, ["39 \\(\\bar\\Sigma^-\\) S019", "−1 B", "—", "—", "½", "1189.37(7) F"]⟩,
  ⟨"T", 40, 93, ["40 \\(\\Sigma^0\\) S021", "0 B", "—", "—", "½", "1192.642(24) F"]⟩,
  ⟨"T", 41, 94, ["41 \\(\\bar\\Sigma^0\\) S021", "0 B", "—", "—", "½", "1192.642(24) F"]⟩,
  ⟨"T", 42, 95, ["42 \\(\\Sigma^-\\) S020", "−1 B", "—", "—", "½", "1197.449(29) F"]⟩,
  ⟨"T", 43, 96, ["43 \\(\\bar\\Sigma^+\\) S020", "+1 I", "—", "—", "½", "1197.449(29) F"]⟩,
  ⟨"T", 44, 97, ["44 \\(\\Xi^0\\) S023", "0 B", "—", "—", "½", "1314.86(20) F"]⟩,
  ⟨"T", 45, 98, ["45 \\(\\bar\\Xi^0\\) S023", "0 B", "—", "—", "½", "1314.86(20) F"]⟩,
  ⟨"T", 46, 99, ["46 \\(\\Xi^-\\) S022", "−1 B", "—", "—", "½", "1321.71(7) F"]⟩,
  ⟨"T", 47, 100, ["47 \\(\\bar\\Xi^+\\) S022", "+1 B", "—", "—", "½", "1321.71(7) F¹"]⟩,
  ⟨"T", 48, 101, ["48 \\(\\Omega^-\\) S024", "−1 B", "—", "—", "3/2", "1672.45(29) F"]⟩,
  ⟨"T", 49, 102, ["49 \\(\\bar\\Omega^+\\) S024", "+1 B", "—", "—", "3/2", "1672.45(29) F¹"]⟩,
  ⟨"T", 50, 103, ["50 \\(\\Delta^-\\) B033", "−1 B", "—", "—", "3/2", "1230–1232–1234 E²"]⟩,
  ⟨"T", 51, 104, ["51 \\(\\bar\\Delta^+\\) B033", "+1 I", "—", "—", "3/2", "1230–1232–1234 E²"]⟩,
  ⟨"T", 52, 105, ["52 \\(\\Delta^0\\) B033", "0 B", "—", "—", "3/2", "1230–1232–1234 E²"]⟩,
  ⟨"T", 53, 106, ["53 \\(\\bar\\Delta^0\\) B033", "0 I", "—", "—", "3/2", "1230–1232–1234 E²"]⟩,
  ⟨"T", 54, 107, ["54 \\(\\Delta^+\\) B033", "+1 B", "—", "—", "3/2", "1230–1232–1234 E²"]⟩,
  ⟨"T", 55, 108, ["55 \\(\\bar\\Delta^-\\) B033", "−1 I", "—", "—", "3/2", "1230–1232–1234 E²"]⟩,
  ⟨"T", 56, 109, ["56 \\(\\Delta^{++}\\) B033", "+2 B", "—", "—", "3/2", "1230–1232–1234 E²"]⟩,
  ⟨"T", 57, 110, ["57 \\(\\bar\\Delta^{--}\\) B033", "−2 B", "—", "—", "3/2", "1230–1232–1234 E²"]⟩,
  ⟨"T", 58, 111, ["58 \\(\\Lambda_c^+\\) S033", "+1 B", "—", "—", "½", "2286.46(14) F"]⟩,
  ⟨"T", 59, 112, ["59 \\(\\bar\\Lambda_c^-\\) S033", "−1 B", "—", "—", "½", "2286.46(14) F"]⟩,
  ⟨"T", 60, 113, ["60 \\(\\Sigma_c^0(2455)\\) B104", "0 B", "—", "—", "½", "2453.97(14) F²"]⟩,
  ⟨"T", 61, 114, ["61 \\(\\bar\\Sigma_c^0(2455)\\) B104", "0 B", "—", "—", "½", "2453.97(14) F²"]⟩,
  ⟨"T", 62, 115, ["62 \\(\\Sigma_c^+(2455)\\) B104", "+1 B", "—", "—", "½", "2453.97(14) F²"]⟩,
  ⟨"T", 63, 116, ["63 \\(\\bar\\Sigma_c^-(2455)\\) B104", "−1 I", "—", "—", "½", "2453.97(14) F²"]⟩,
  ⟨"T", 64, 117, ["64 \\(\\Sigma_c^{++}(2455)\\) B104", "+2 B", "—", "—", "½", "2453.97(14) F²"]⟩,
  ⟨"T", 65, 118, ["65 \\(\\bar\\Sigma_c^{--}(2455)\\) B104", "−2 B", "—", "—", "½", "2453.97(14) F²"]⟩,
  ⟨"T", 66, 119, ["66 \\(\\Xi_c^0\\) S048", "0 B", "—", "—", "½", "2470.50(25) F"]⟩,
  ⟨"T", 67, 120, ["67 \\(\\bar\\Xi_c^0\\) S048", "0 B", "—", "—", "½", "2470.50(25) F"]⟩,
  ⟨"T", 68, 121, ["68 \\(\\Omega_c^0\\) S047", "0 B", "—", "—", "½", "2695.3(4) F"]⟩,
  ⟨"T", 69, 122, ["69 \\(\\bar\\Omega_c^0\\) S047", "0 I", "—", "—", "½", "2695.3(4) F"]⟩,
  ⟨"T", 70, 123, ["70 \\(\\Xi_{cc}^{++}\\) S068", "+2 B", "—", "—", "?", "3621.6(4) A"]⟩,
  ⟨"T", 71, 124, ["71 \\(\\bar\\Xi_{cc}^{--}\\) S068", "−2 I", "—", "—", "?", "3621.6(4) A"]⟩,
  ⟨"T", 72, 125, ["72 \\(\\Lambda_b^0\\) S040", "0 B", "—", "—", "½", "5619.57(16) A"]⟩,
  ⟨"T", 73, 126, ["73 \\(\\bar\\Lambda_b^0\\) S040", "0 B", "—", "—", "½", "5619.57(16) A"]⟩,
  ⟨"T", 74, 127, ["74 \\(\\Sigma_b^-\\) S026", "−1 B", "—", "—", "½", "5810.56(25) A²"]⟩,
  ⟨"T", 75, 128, ["75 \\(\\bar\\Sigma_b^+\\) S026", "+1 I", "—", "—", "½", "5810.56(25) A²"]⟩,
  ⟨"T", 76, 129, ["76 \\(\\Sigma_b^0\\) S026", "0 I", "—", "—", "½", "5810.56(25) A²"]⟩,
  ⟨"T", 77, 130, ["77 \\(\\bar\\Sigma_b^0\\) S026", "0 I", "—", "—", "½", "5810.56(25) A²"]⟩,
  ⟨"T", 78, 131, ["78 \\(\\Sigma_b^+\\) S026", "+1 B", "—", "—", "½", "5810.56(25) A²"]⟩,
  ⟨"T", 79, 132, ["79 \\(\\bar\\Sigma_b^-\\) S026", "−1 I", "—", "—", "½", "5810.56(25) A²"]⟩,
  ⟨"T", 80, 133, ["80 \\(\\pi^+\\) S008", "+1 B", "—", "—", "0", "139.57039(18) F"]⟩,
  ⟨"T", 81, 134, ["81 \\(\\pi^-\\) S008", "−1 B", "—", "—", "0", "139.57039(18) F"]⟩,
  ⟨"T", 82, 135, ["82 \\(\\pi^0\\) S009", "0 B", "—", "—", "0", "134.9768(5) F"]⟩,
  ⟨"T", 83, 136, ["83 \\(K^+\\) S010", "+1 B", "—", "—", "0", "493.677(15) F"]⟩,
  ⟨"T", 84, 137, ["84 \\(K^-\\) S010", "−1 B", "—", "—", "0", "493.677(15) F"]⟩,
  ⟨"T", 85, 138, ["85 \\(K^0\\) S011", "0 B", "—", "— \\(K\\)", "0", "497.611(13) F"]⟩,
  ⟨"T", 86, 139, ["86 \\(\\bar K^0\\) S011", "0 B", "—", "— \\(K\\)", "0", "497.611(13) F"]⟩,
  ⟨"T", 87, 140, ["87 \\(K_S^0\\) S012", "0 B", "—", "— \\(K\\)", "0", "—"]⟩,
  ⟨"T", 88, 141, ["88 \\(K_L^0\\) S013", "0 B", "—", "— \\(K\\)", "0", "—"]⟩,
  ⟨"T", 89, 142, ["89 \\(\\eta\\) S014", "0 B", "—", "—", "0", "547.862(17) A"]⟩,
  ⟨"T", 90, 143, ["90 \\(D^+\\) S031", "+1 B", "—", "—", "0", "1869.66(5) F"]⟩,
  ⟨"T", 91, 144, ["91 \\(D^-\\) S031", "−1 B", "—", "—", "0", "1869.66(5) F"]⟩,
  ⟨"T", 92, 145, ["92 \\(D^0\\) S032", "0 B", "—", "— \\(D\\)", "0", "1864.84(4) F"]⟩,
  ⟨"T", 93, 146, ["93 \\(\\bar D^0\\) S032", "0 B", "—", "— \\(D\\)", "0", "1864.84(4) F"]⟩,
  ⟨"T", 94, 147, ["94 \\(D_s^+\\) S034", "+1 B", "—", "—", "0", "1968.35(7) F"]⟩,
  ⟨"T", 95, 148, ["95 \\(D_s^-\\) S034", "−1 B", "—", "—", "0", "1968.35(7) F"]⟩,
  ⟨"T", 96, 149, ["96 \\(B^+\\) S041", "+1 B", "—", "—", "0", "5279.41(7) F"]⟩,
  ⟨"T", 97, 150, ["97 \\(B^-\\) S041", "−1 B", "—", "—", "0", "5279.41(7) F"]⟩,
  ⟨"T", 98, 151, ["98 \\(B_d^0\\) S042", "0 B", "—", "— \\(B_d\\)", "0", "5279.72(8) F"]⟩,
  ⟨"T", 99, 152, ["99 \\(\\bar B_d^0\\) S042", "0 B", "—", "— \\(B_d\\)", "0", "5279.72(8) F"]⟩,
  ⟨"T", 100, 153, ["100 \\(B_s^0\\) S086", "0 B", "—", "— \\(B_s\\)", "0", "5366.93(10) F"]⟩,
  ⟨"T", 101, 154, ["101 \\(\\bar B_s^0\\) S086", "0 B", "—", "— \\(B_s\\)", "0", "5366.93(10) F"]⟩,
  ⟨"T", 102, 155, ["102 \\(B_c^+\\) S091", "+1 B", "—", "—", "0", "6274.47(32) A"]⟩,
  ⟨"T", 103, 156, ["103 \\(B_c^-\\) S091", "−1 I", "—", "—", "0", "6274.47(32) A"]⟩,
  ⟨"T", 104, 157, ["104 \\(J/\\psi\\) M070", "0 B", "—", "—", "1", "3096.900(6) A"]⟩,
  ⟨"T", 105, 158, ["105 \\(\\Upsilon(1S)\\) M049", "0 B", "—", "—", "1", "9460.40(10) A"]⟩,
  ⟨"T", 106, 159, ["106 \\(P_c(4312)^+\\) B185", "+1 B", "—", "—", "?", "\\(4311.9^{+7.0}_{-0.9}\\) A"]⟩,
  ⟨"T", 107, 160, ["107 \\(Z_c(3900)^+\\) M210", "+1 B", "—", "—", "1", "3886.7(2.3) A"]⟩,
  ⟨"T", 108, 161, ["108 \\(T_{cc}^+\\) M265", "+1 B", "—", "—", "?", "\\((3874.75\\pm0.10)-i(0.024^{+0.001}_{-0.007})\\) V"]⟩,
  ⟨"T", 109, 162, ["109 \\(\\Xi_{cc}^{+}\\) S065", "+1 B, candidate", "—", "—", "?", "3518.9(9) A, positive channels"]⟩,
  ⟨"T", 110, 163, ["110 \\(\\bar\\Xi_{cc}^{-}\\) S065", "−1 I", "—", "—", "?", "3518.9(9) A, copied"]⟩
]

def targetRows : List TRow := targetRows_0 ++ targetRows_1 ++ targetRows_2 ++ targetRows_3 ++ targetRows_4 ++ targetRows_5 ++ targetRows_6 ++ targetRows_7 ++ targetRows_8


/-- The literal listing fields a target table prints. -/
inductive Fld | line | row | entry | charge | spin | ref | value | energy
  deriving DecidableEq, Repr

def fieldsOf : String → List Fld
  | "Q" => [.line, .entry, .charge]
  | "C" => [.line, .entry]
  | "F" => [.row, .entry]
  | "S" => [.row, .entry, .spin]
  | "I" => [.row, .ref, .value]
  | "G" => [.line, .entry]
  | "E" => [.entry, .charge]
  | "T" => [.row, .entry, .charge, .spin, .energy]
  | _ => []

def cellL (t : TRow) (i : ℕ) : List Char := (t.cells.getD i "").toList

def stripPrefix (p l : List Char) : Option (List Char) := if p.isPrefixOf l then some (l.drop p.length) else none

def stripSuffix (p l : List Char) : List Char := if p.reverse.isPrefixOf l.reverse then l.take (l.length - p.length) else l

/-- I's energy cell: (printed value part, reference part); `Same X range` prints no value. -/
def iParts (l : List Char) : Option (List Char) × List Char :=
  match stripPrefix "Same ".toList l with
  | some rest => (none, stripSuffix " range".toList rest)
  | none => match splitLastComma l with
    | some (v, r) => (some v, r)
    | none => (none, l)

def superscripts : List Char := ['¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹', '⁰']

/-- The closing table's whole-energy cell: the part before the first `, `, footnote marks removed. -/
def tEnergyCell (l : List Char) : List Char :=
  ((splitFirstComma l).elim l (·.1)).reverse.dropWhile (superscripts.contains ·) |>.reverse

/-- The target side: which cell, which part (the column rules of `closures.json`). -/
def tgt (t : TRow) : Fld → Option (List Char)
  | .line => if t.doc ∈ ["Q", "C", "G"] then some (cellL t 0) else none
  | .row => if t.doc ∈ ["F", "S"] then some (cellL t 0) else if t.doc ∈ ["I", "T"] then some (tok0L (cellL t 0)) else none
  | .entry => match t.doc with
    | "Q" => some (tok0L (cellL t 1))
    | "C" => some (cellL t 1) | "G" => some (cellL t 1)
    | "F" => some ((splitLastComma (cellL t 1)).elim (cellL t 1) (·.2))
    | "S" => some (cellL t 2)
    | "E" => some (cellL t 0)
    | "T" => some (tokLastL (cellL t 0))
    | _ => none
  | .charge => match t.doc with
    | "Q" => some (cellL t 2) | "E" => some (cellL t 2)
    | "T" => some (tok0L (cellL t 1))
    | _ => none
  | .spin => match t.doc with
    | "S" => some (cellL t 3)
    | "T" => some ((splitFirstComma (cellL t 4)).elim (cellL t 4) (·.1))
    | _ => none
  | .ref => if t.doc = "I" then some (iParts (cellL t 1)).2 else none
  | .value => if t.doc = "I" then (iParts (cellL t 1)).1 else none
  | .energy => if t.doc = "T" then some (tEnergyCell (cellL t 5)) else none

def natL (n : ℕ) : List Char := (toString n).toList

/-- Charge with U+2212 for `-`; blank as U+2014 (Q, E) or `na` (T, with thirds as U+2153, U+2154). -/
def chargeQ (q : String) : List Char := if q = "" then ['—'] else q.toList.map (fun c => if c = '-' then '−' else c)

def chargeT (q : String) : List Char :=
  if q = "" then "na".toList else
  let l := chargeQ q
  if "1/3".toList.reverse.isPrefixOf l.reverse then l.take (l.length - 3) ++ ['⅓']
  else if "2/3".toList.reverse.isPrefixOf l.reverse then l.take (l.length - 3) ++ ['⅔'] else l

/-- The listing's `[ID; type]` as `ID type`; the row's Entry when the energy cell is blank. -/
def refOf (s : SRow) : Option (List Char) :=
  if s.energy = "" then some s.entry.toList else
  let l := s.energy.toList
  let inside := ((l.dropWhile (· ≠ '[')).drop 1).takeWhile (· ≠ ']')
  (splitAt2 ';' ' ' inside).map (fun p => p.1 ++ [' '] ++ p.2)

/-- Concise notation `v(e)` for a symmetric `v+-e MeV|GeV [..]` cell (`e < 1`: its digits without leading zeros;
otherwise `e` as printed), GeV marked; `Blank` for a blank cell; no projection otherwise. -/
def conciseOf (s : SRow) : Option (List Char) :=
  if s.energy = "" then some "Blank".toList else
  let l := s.energy.toList
  match splitAt2 '+' '-' l with
  | none => none
  | some (v0, rest) =>
    let v := stripSuffix [' '] v0
    let e := tok0L rest
    let unitTail := (rest.drop (e.length + 1))
    let unit := tok0L unitTail
    let tail := unitTail.drop (unit.length + 1)
    if !(unit = "MeV".toList ∨ unit = "GeV".toList) ∨ tail.head? ≠ some '[' ∨ (parseDecL v).isNone ∨ (parseDecL e).isNone then none else
    let ed := match e.splitOn '.' with
      | [['0'], b] => b.dropWhile (· = '0')
      | _ => e
    some (v ++ ['('] ++ ed ++ [')'] ++ (if unit = "GeV".toList then " GeV".toList else []))

def isDigitDot (c : Char) : Bool := c.isDigit || c = '.'

/-- The documents' rendering of the four other listing forms (MeV unmarked): an upper limit `<1 E-x u (upper
limit)` as `\(<10^{-x}\) u`; a range `a TO b TO c MeV (range)` as `a–b–c`; an asymmetric `v+a-b MeV` as
`\(v^{+a}_{-b}\)`; a complex pole `(v+-e) - i (w+a-b) MeV` as `\((v\pm e)-i(w^{+a}_{-b})\)`. -/
def latexOf (s : SRow) : Option (List Char) :=
  let l := s.energy.toList
  match stripPrefix "<1 E-".toList l with
  | some rest =>
    let x := rest.takeWhile Char.isDigit
    let unit := tok0L ((rest.drop x.length).drop 1)
    some ("\\(<10^{-".toList ++ x ++ "}\\) ".toList ++ unit)
  | none =>
  match stripPrefix ['('] l with
  | some rest =>
    match splitAt2 '+' '-' rest with
    | some (v, r1) =>
      let e := r1.takeWhile (· ≠ ')')
      match stripPrefix ") - i (".toList (r1.drop e.length) with
      | some r2 =>
        let w := r2.takeWhile isDigitDot
        match r2.drop w.length with
        | '+' :: r4 =>
          let a := r4.takeWhile isDigitDot
          let b := ((r4.drop a.length).drop 1).takeWhile isDigitDot
          if (tok0L ((r4.drop (a.length + 1 + b.length)).drop 2)) = "MeV".toList then
            some ("\\((".toList ++ v ++ "\\pm".toList ++ e ++ ")-i(".toList ++ w ++ "^{+".toList ++ a ++
              "}_{-".toList ++ b ++ "})\\)".toList)
          else none
        | _ => none
      | none => none
    | none => none
  | none =>
  let toks := l.splitOn ' '
  if toks.contains "TO".toList then
    let nums := (toks.takeWhile (· ≠ "MeV".toList)).filter (· ≠ "TO".toList)
    if (toks.dropWhile (· ≠ "MeV".toList)).take 2 = ["MeV".toList, "(range)".toList] then
      some (List.intercalate ['–'] nums) else none
  else
    let t0 := tok0L l
    let v := t0.takeWhile isDigitDot
    match t0.drop v.length with
    | '+' :: r =>
      let a := r.takeWhile isDigitDot
      match r.drop a.length with
      | '-' :: b =>
        if !v.isEmpty && !a.isEmpty && !b.isEmpty && b.all isDigitDot &&
            (toks.drop 1).head? = some "MeV".toList then
          some ("\\(".toList ++ v ++ "^{+".toList ++ a ++ "}_{-".toList ++ b ++ "}\\)".toList)
        else none
      | _ => none
    | _ => none

/-- The value as the documents render it: concise for a symmetric decimal, the forms of `latexOf` otherwise. -/
def valueOf (s : SRow) : Option (List Char) := (conciseOf s).orElse (fun _ => latexOf s)

/-- The listing's value type as the closing table abbreviates it (T49: "A, F, V, E and L denote the listing's
average, constrained combined result, evaluation, estimate and limit"). -/
def typeLetter (s : SRow) : List Char :=
  let inside := ((s.energy.toList.dropWhile (· ≠ '[')).drop 1).takeWhile (· ≠ ']')
  match (splitAt2 ';' ' ' inside).map (·.2) with
  | some t => if t = "AC".toList then ['A'] else if t = "FC".toList then ['F'] else t
  | none => []

/-- The projection of the frozen row onto a field of a table. -/
def proj (doc : String) (s : SRow) : Fld → Option (List Char)
  | .line => some (natL (8 + s.r))
  | .row => some (natL s.r)
  | .entry => some s.entry.toList
  | .charge => some (if doc = "T" then chargeT s.charge else chargeQ s.charge)
  | .spin => some (if doc = "T" then (if s.j = "" then "na".toList else if s.j = "1/2" then ['½'] else s.j.toList)
                   else (if s.j = "" then ['·'] else s.j.toList))
  | .ref => refOf s
  | .value => valueOf s
  | .energy =>
    if s.entry.toList.head? = some 'Q' then none
    else if s.energy = "" then some ['—']
    else (valueOf s).map (fun v => v ++ [' '] ++ typeLetter s)

def srcOf (t : TRow) : Option SRow := sourceRows.find? (fun s => s.r == t.r)

/-- Every (table row, field) pair the tables print. -/
def allPairs : List (TRow × Fld) := targetRows.flatMap (fun t => (fieldsOf t.doc).map (fun f => (t, f)))

/-- The covered fields: the target prints the field and the projection rule applies. -/
def covered : List (TRow × Fld) :=
  allPairs.filter (fun p => (tgt p.1 p.2).isSome && ((srcOf p.1).bind (fun s => proj p.1.doc s p.2)).isSome)

/-- The excluded fields, for the record. -/
def excluded : List (String × ℕ × Fld) :=
  (allPairs.filter (fun p => !((tgt p.1 p.2).isSome && ((srcOf p.1).bind (fun s => proj p.1.doc s p.2)).isSome))).map
    (fun p => (p.1.doc, p.1.r, p.2))

def agrees (p : TRow × Fld) : Bool := tgt p.1 p.2 == (srcOf p.1).bind (fun s => proj p.1.doc s p.2)

set_option maxRecDepth 100000 in
theorem covered_agree : covered.all agrees = true := by decide +kernel

/-- The covered cells as a type. -/
abbrev Cell : Type := Fin covered.length

def targetCell (c : Cell) : String := String.ofList ((tgt (covered.get c).1 (covered.get c).2).getD [])

def sourceProjection (c : Cell) : String :=
  String.ofList ((((srcOf (covered.get c).1).bind (fun s => proj (covered.get c).1.doc s (covered.get c).2))).getD [])

theorem cell_eq (c : Cell) : targetCell c = sourceProjection c := by
  have h := List.all_eq_true.mp covered_agree (covered.get c) (List.get_mem covered c)
  unfold agrees at h
  rw [beq_iff_eq] at h
  unfold targetCell sourceProjection
  rw [h]

set_option maxRecDepth 100000 in
/-- The record: 2420 printed literal fields, 2392 covered. Excluded: the I value cells that print no value ('Same ...', rows 51, 52, 53, 54, 55, 56, 57, 61, 62, 63, 65, 75, 76, 77, 79) and the closing table's whole-energy cells of the quark entries (rows 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25; T49: 'numbers are whole rest energies', the listing's quark values are scheme quantities). -/
theorem covered_record :
    allPairs.length = 2420 ∧ covered.length = 2392 ∧
      excluded = [("I", 51, .value), ("I", 52, .value), ("I", 53, .value), ("I", 54, .value), ("I", 55, .value), ("I", 56, .value), ("I", 57, .value), ("I", 61, .value), ("I", 62, .value), ("I", 63, .value), ("I", 65, .value), ("I", 75, .value), ("I", 76, .value), ("I", 77, .value), ("I", 79, .value), ("T", 13, .energy), ("T", 14, .energy), ("T", 15, .energy), ("T", 16, .energy), ("T", 17, .energy), ("T", 18, .energy), ("T", 19, .energy), ("T", 20, .energy), ("T", 21, .energy), ("T", 22, .energy), ("T", 23, .energy), ("T", 24, .energy), ("T", 25, .energy)] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Every I cell `Same X` stands for the nearest earlier printed row: that row has the same reference and its frozen row has the same energy cell. -/
theorem same_cells :
    (targetRows.filter (fun t => t.doc == "I" && "Same ".toList.isPrefixOf (cellL t 1))).all (fun t =>
      match ((targetRows.filter (fun u => u.doc == "I" && decide (u.r < t.r) && (iParts (cellL u 1)).1.isSome)).getLast?) with
      | some u => (iParts (cellL u 1)).2 == (iParts (cellL t 1)).2 && (srcOf u).map (·.energy) == (srcOf t).map (·.energy)
      | none => false) = true := by
  decide +kernel

end Pilot.Instance.RowJoin

/-- **Closure** of `row_join_goal` on the covered literal fields: every covered target field equals the projection of its identified frozen row (contract B3; transcription, readiness A). -/
theorem Pilot.Closed.row_join_goal_closed :
    Patterns.Finite.Targets.row_join_goal Pilot.Instance.RowJoin.Cell Pilot.Instance.RowJoin.targetCell Pilot.Instance.RowJoin.sourceProjection := by
  intro c
  exact Pilot.Instance.RowJoin.cell_eq c

/-! ## Axioms of the closures (the log keeps the output) -/

#print axioms Pilot.Closed.coleman_glashow_goal_closed
#print axioms Pilot.Closed.sigma_c_spacing_goal_closed
#print axioms Pilot.Closed.colour_census_goal_closed
#print axioms Pilot.Closed.colour_comparison_values_goal_closed
#print axioms Pilot.Closed.roster_name_spin_goal_closed
#print axioms Pilot.Closed.bottom_share_family_goal_closed
#print axioms Pilot.Closed.row_join_goal_closed
