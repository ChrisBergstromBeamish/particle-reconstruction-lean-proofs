import Mathlib

/-!
# Pilot.R.Parse: reading printed decimals from verbatim evidence text (track R, 29 November 2026)

A decimal printed in an evidence cell is read here, in Lean, from the verbatim string, so that every value used by
a data repair is checked against its text by the kernel (`decide +kernel`), not typed by hand. Structural
recursion only; no `partial`.
-/

namespace Pilot.R.Parse

/-- Split off the leading decimal digits. -/
def takeDigits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if c.isDigit then ((c :: (takeDigits cs).1), (takeDigits cs).2) else ([], c :: cs)

/-- The natural number written by a list of decimal digits. -/
def natOfDigits (ds : List Char) : ℕ := ds.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

/-- An unsigned decimal `digits[.digits]` at the head, with the rest of the text. -/
def parseUDec (s : List Char) : Option (ℚ × List Char) :=
  match takeDigits s with
  | ([], _) => none
  | (a, '.' :: r) =>
    match takeDigits r with
    | (b, r') => some (((natOfDigits (a ++ b) : ℕ) : ℚ) / 10 ^ b.length, r')
  | (a, r) => some (((natOfDigits a : ℕ) : ℚ), r)

/-- A signed decimal at the head. -/
def parseSDec : List Char → Option (ℚ × List Char)
  | '-' :: r => (parseUDec r).map (fun p => (-p.1, p.2))
  | '+' :: r => parseUDec r
  | r => parseUDec r

/-- The value and the symmetric error of a summary cell printed `v+-e …` or `(v+-e)E-k …`. -/
def parseVE (s : String) : Option (ℚ × ℚ) :=
  match s.toList with
  | '(' :: r =>
    match parseSDec r with
    | some (v, '+' :: '-' :: r2) =>
      match parseUDec r2 with
      | some (e, ')' :: 'E' :: '-' :: r3) =>
        some (v / 10 ^ natOfDigits (takeDigits r3).1, e / 10 ^ natOfDigits (takeDigits r3).1)
      | some (e, ')' :: 'E' :: '+' :: r3) =>
        some (v * 10 ^ natOfDigits (takeDigits r3).1, e * 10 ^ natOfDigits (takeDigits r3).1)
      | _ => none
    | _ => none
  | cs =>
    match parseSDec cs with
    | some (v, '+' :: '-' :: r2) => (parseUDec r2).map (fun p => (v, p.1))
    | _ => none

/-- The printed central value at the head of an energy cell (its leading signed decimal). -/
def printedCentral (s : String) : Option ℚ := (parseSDec s.toList).map (·.1)

end Pilot.R.Parse
