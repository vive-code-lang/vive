-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Ports
import Vive.Surface.Frame.TypeAnnotation

/-! Project the declared places into the Core input frame and its two
    completion clauses. New result sites allocate absent formals. -/
namespace Vive.Surface.Frame.Logical

structure Schema where
  known : PlaceTable
  declared : List Parameter
  inputs : List Parameter
  outputs : List Parameter
  errors : List Parameter
  added : List Parameter
  failure : List String
  spawn? : Option Bool
  /-- Only refusal roles consult the success names and their types. -/
  success : PlaceTable
  indexed : errors ≠ [] → success = indexPlaces outputs

def failureParameter (defaults : PlaceTypes) (known : PlaceTable) (outputs : PlaceTable)
    (field : FailurePlace) : Option Parameter :=
  let (n,ty) := field
  match ty with
  | some t => some {name := n,ty := t}
  | none =>
    if known.contains n || outputs.contains n then none
    else (defaults.lookup n).map fun t => {name := n,ty := t}

def Ports.schema (p : Ports) (defaults : PlaceTypes) : Schema :=
  let known := p.known
  let success := if p.failure.isEmpty then {} else indexPlaces p.outputs
  let errors := p.failure.filterMap (failureParameter defaults known success)
  let errorOnly := errors.filter fun x => !success.contains x.name
  let added := (p.outputs ++ errorOnly).filter fun q => !known.contains q.name
  ⟨known,p.declared,p.declared.filter (·.mode != "out"),p.outputs,errors,added,p.failure.map Prod.fst,p.spawn?,success,
    by cases h : p.failure <;> simp [errors,success,h]⟩

def Parameter.label (p : Parameter) := if p.inputPath.isEmpty then p.name else ".".intercalate p.inputPath

namespace Schema

def taken (s : Schema) := s.inputs.filter (·.mode == "take")

def allowed (s : Schema) := (s.taken ++ s.declared.filter (·.mode == "out") ++ s.added).map Parameter.name

def successFits (s : Schema) (x : Parameter) :=
  match s.known[x.name]? with
  | some p => ["out","take"].contains p.mode && x.ty == p.ty
  | none => true

def failureFits (s : Schema) (x : Parameter) :=
  !(s.known[x.name]?.any (·.ty != x.ty)) &&
    !(s.success[x.name]?.any (·.ty != x.ty))

@[specialize] def each (site : Token) (xs : List α) (ok : α → Bool) (problem : α → String) : Parse Unit := do
  if let some x := xs.find? (!ok ·) then Surface.syntaxError site (problem x)

def distinctNames (site : Token) (kind : String) (names : List String) : Parse Unit :=
  match Identifier.distinct kind names with
  | .ok _ => pure ()
  | .error why => Surface.syntaxError site why

private def label (s : Schema) (name : String) : String :=
  (s.known[name]?).elim name Parameter.label

def trailingDefaults (site : Token) (ps : List Parameter) : Parse Unit :=
  each site (ps.dropWhile (·.defaultValue?.isNone)) (·.defaultValue?.isSome)
    fun p => s!"required result '{p.name}' follows a default"

def validate (s : Schema) (site : Token) : Parse Unit := do
  let roots := Std.HashSet.ofList (s.inputs.filterMap (·.inputPath.head?))
  each site s.added (fun p => !roots.contains p.name) fun p => s!"duplicate input name '{p.name}'"
  trailingDefaults site s.outputs
  each site s.outputs s.successFits fun x => s!"success result '{label s x.name}' must match a result place or a taken input"
  each site s.errors s.failureFits fun x => s!"conflicting failure type for '{label s x.name}'"
  distinctNames site "parameter or output" ((s.declared ++ s.added).map Parameter.name)
  distinctNames site "success output" (s.outputs.map Parameter.name)
  distinctNames site "failure place" s.failure
  if s.failure.isEmpty then return
  let allowed := Std.HashSet.ofList s.allowed
  each site s.failure allowed.contains fun f => s!"unknown or already retained failure place '{label s f}'"

/-- Bind a loan to the nearest enclosing group that declares its source.
    Keep the written name when no group matches so it goes through the
    ordinary Core source lookup. -/
private def anchor (known : PlaceTable) (tail : List String) (original : String)
    (parent : List String) : String :=
  let path := parent.reverse ++ tail
  match known.member? path, parent with
  | some name, _ => name
  | none, [] => original
  | none, _ :: rest => anchor known tail original rest

def resolveType (known : PlaceTable) (p : Parameter) : String :=
  if !p.ty.contains '@' || (p.inputPath.isEmpty && !p.ty.contains '.') then p.ty
  else mapAnchors p.ty fun n => anchor known (n.splitOn ".") n p.inputPath.reverse.tail

abbrev annotation (s : Schema) (p : Parameter) := resolveType s.known p

/-- A named place can request flow typing with `:vacant`. An anonymous
    result always carries the type from its declaration. -/
def slot (s : Schema) (p : Parameter) (vacant : Bool) : Source.Field :=
  let ty := s.annotation p
  let inferred := ty == "vacant" && p.name != anonymousResult
  let mode := if !vacant && p.mode.isEmpty then .read
    else if p.mode == "val" then .value
    else if p.mode == "edit" then .edit else .place
  .slot {name := p.name, type := if inferred then none else some ty,
         live := !vacant && !inferred, mode}

/-- Preserve the written formal order. Both exits inherit the live entry
    places unless the caller transfers one of them. -/
def frame (s : Schema) : Source.Signature :=
  let entry := s.declared.map (fun p => s.slot p (p.mode == "out")) ++ s.added.map (s.slot · true)
  let inherit := !s.inputs.any (·.mode == "take")
  let kept := if inherit then [] else (s.inputs.filter (·.mode != "take")).map Parameter.name
  {entry, ok := ⟨inherit, kept ++ s.outputs.map Parameter.name⟩, err := ⟨inherit, kept ++ s.failure⟩, spawn? := s.spawn?}

def inputDefaults? (ps : List Parameter) : Option (List (String × Int)) :=
  let values := ps.filterMap fun p => p.defaultValue?.map (p.name,·)
  if values.isEmpty then none else some values

def inputPaths? (inputs : List Parameter) : Option (List (String × List String)) :=
  let paths := inputs.filterMap fun p => if p.inputPath.isEmpty then none else some (p.name,p.inputPath)
  if paths.isEmpty then none else some paths

def readOnlyNames (inputs : List Parameter) : Std.HashSet String :=
  .ofList ((inputs.filter (·.mode.isEmpty)).map Parameter.name)

def enrich (s : Schema) (frame : Source.Signature) : Source.Signature :=
  let logical : Source.LogicalCall := {
    inputPaths? := inputPaths? s.inputs
    consumed := .ofList (s.taken.map Parameter.name)
    defaults? := inputDefaults? s.declared
    success := s.outputs.map Parameter.name, failure := s.failure }
  {frame with logical := some logical}

end Schema
end Vive.Surface.Frame.Logical
