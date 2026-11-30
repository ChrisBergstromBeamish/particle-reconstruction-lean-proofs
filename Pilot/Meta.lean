import Lean

/-!
# Pilot.Meta: the machine reading of the Lean code (decomposition pilot, 29 November 2026)

This module proves nothing about physics and is not certified. It is the tool by which the pilot
reads, from the elaborated code itself, which declaration uses which (step 1 of the pilot,
"decouple"), and checks the guard (no added premise).

For every declaration in a module whose name starts with one of the given prefixes it records:
* its kind and module;
* the constants used by its statement (`typeUses`) and by its body or proof (`valueUses`);
* every hypothesis of its statement that is a proposition, with the head constant of that
  proposition (`propHyps`), and the head constant of its conclusion (`conclHead`);
* for a theorem, the axioms it rests on (`axioms`, by `Lean.collectAxioms`).

The records are written as JSON by `writeDeps`. A driver file calls it after importing the
modules to be read.
-/

open Lean Meta

namespace Pilot.Meta

/-- One hypothesis of a statement: its binder name and the head constant of its proposition. -/
structure Hyp where
  binder : String
  head : String
  deriving ToJson

/-- What the pilot records of one declaration. -/
structure DeclRecord where
  name : String
  module : String
  kind : String
  typeUses : Array String
  valueUses : Array String
  propHyps : Array Hyp
  conclHead : String
  axioms : Array String
  deriving ToJson

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

/-- The head constant of a proposition, or a marker when it has none. -/
def headName (t : Expr) : String :=
  match t.getAppFn.constName? with
  | some c => c.toString
  | none => if t.isForall then "<forall>" else "<no head>"

/-- The propositional hypotheses of a statement, and the head of its conclusion. -/
def hypsAndConclusion (ty : Expr) : MetaM (Array Hyp × String) :=
  forallTelescope ty fun xs body => do
    let mut out : Array Hyp := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then
        out := out.push { binder := (← x.fvarId!.getUserName).toString, head := headName t }
    return (out, headName body)

def inScope (prefixes : List Name) (m : Name) : Bool :=
  prefixes.any (fun p => p.isPrefixOf m)

/-- The records of every imported declaration of the modules under `prefixes`, sorted by name. -/
def collect (prefixes : List Name) : MetaM (Array DeclRecord) := do
  let env ← getEnv
  let mut out : Array DeclRecord := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if !inScope prefixes m then continue
    let vu := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => #[]
    let (hs, concl) ← hypsAndConclusion ci.type
    let ax ← match ci with
      | .thmInfo _ => collectAxioms n
      | _ => pure #[]
    out := out.push {
      name := n.toString, module := m.toString, kind := kindOf ci,
      typeUses := ci.type.getUsedConstants.map (·.toString),
      valueUses := vu.map (·.toString),
      propHyps := hs, conclHead := concl,
      axioms := ax.map (·.toString) }
  return out.qsort (fun a b => a.name < b.name)

/-- Write the records of the modules under `prefixes` to `path` as JSON. -/
def writeDeps (prefixes : List Name) (path : System.FilePath) : MetaM Unit := do
  let recs ← collect prefixes
  IO.FS.writeFile path ((toJson recs).pretty ++ "\n")
  logInfo m!"{recs.size} declarations written to {path}"

end Pilot.Meta
