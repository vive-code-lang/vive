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

def failureParameter (defaults : PlaceTypes) (known : PlaceTable) (outputs : List Parameter)
    (field : FailurePlace) : Option Parameter :=
  let (n,ty) := field
  match ty with
  | some t => some {name := n,ty := t}
  | none =>
    if known.contains n || outputs.any (·.name == n) then none
    else (defaults.lookup n).map fun t => {name := n,ty := t}

def Ports.schema (p : Ports) (defaults : PlaceTypes) : Schema :=
  let known := p.known
  let errors := p.failure.filterMap (failureParameter defaults known p.outputs)
  let errorOnly := errors.filter fun x => !p.outputs.any (·.name == x.name)
  let added := (p.outputs ++ errorOnly).filter fun q => !known.contains q.name
  ⟨known,p.declared,p.declared.filter (·.mode != "out"),p.outputs,errors,added,p.failure.map Prod.fst⟩

namespace Schema

def taken (s : Schema) := s.inputs.filter (·.mode == "take")

def allowed (s : Schema) := (s.taken ++ s.declared.filter (·.mode == "out") ++ s.added).map Parameter.name

def successFits (s : Schema) (x : Parameter) :=
  match s.known[x.name]? with
  | some p => ["out","take"].contains p.mode && x.ty == p.ty
  | none => true

def failureFits (s : Schema) (x : Parameter) :=
  !(s.known[x.name]?.any (·.ty != x.ty)) &&
    !s.outputs.any (fun y => y.name == x.name && y.ty != x.ty)

@[specialize] def each (site : Token) (xs : List α) (ok : α → Bool) (problem : α → String) : Parse Unit := do
  if let some x := xs.find? (!ok ·) then Surface.syntaxError site (problem x)

private def label (s : Schema) (name : String) : String :=
  match s.known[name]? with
  | some p => if p.inputPath.isEmpty then name else ".".intercalate p.inputPath
  | none => name

def validate (s : Schema) (site : Token) : Parse Unit := do
  let roots := Std.HashSet.ofList (s.inputs.filterMap (·.inputPath.head?))
  each site s.added (fun p => !roots.contains p.name) fun p => s!"duplicate input name '{p.name}'"
  let suffix := s.inputs.dropWhile (·.defaultValue?.isNone)
  each site suffix (·.defaultValue?.isSome) fun p => s!"required input '{p.name}' follows a default"
  each site s.outputs s.successFits fun x => s!"success result '{label s x.name}' must match a result place or a taken input"
  each site s.errors s.failureFits fun x => s!"conflicting failure type for '{label s x.name}'"
  unless Vive.allDistinct ((s.declared ++ s.added).map Parameter.name) do Surface.syntaxError site "duplicate parameter or output"
  unless Vive.allDistinct (s.outputs.map Parameter.name) do Surface.syntaxError site "duplicate success output"
  unless Vive.allDistinct s.failure do Surface.syntaxError site "duplicate failure place"
  each site s.failure s.allowed.contains fun f => s!"unknown or already retained failure place '{label s f}'"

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
  .slot {name := p.name, type := if inferred then none else some ty,
         live := !vacant && !inferred, byValue := p.mode == "val"}

/-- Preserve the written formal order. Both exits inherit the live entry
    places unless the caller transfers one of them. -/
def frame (s : Schema) : Source.Signature :=
  let entry := s.declared.map (fun p => s.slot p (p.mode == "out")) ++ s.added.map (s.slot · true)
  let inherit := !s.inputs.any (·.mode == "take")
  let kept := if inherit then [] else (s.inputs.filter (·.mode != "take")).map Parameter.name
  {entry, ok := ⟨inherit, kept ++ s.outputs.map Parameter.name⟩, err := ⟨inherit, kept ++ s.failure⟩}

def inputDefaults? (ps : List Parameter) : Option (List (String × Int)) :=
  let values := ps.filterMap fun p => p.defaultValue?.map (p.name,·)
  if values.isEmpty then none else some values

def inputPaths? (inputs : List Parameter) : Option (List (String × List String)) :=
  let paths := inputs.filterMap fun p => if p.inputPath.isEmpty then none else some (p.name,p.inputPath)
  if paths.isEmpty then none else some paths

def readOnlyNames (inputs : List Parameter) : Std.HashSet String :=
  .ofList ((inputs.filter (·.mode.isEmpty)).map Parameter.name)

def enrich (s : Schema) (frame : Source.Signature) : Source.Signature :=
  let ordinary := readOnlyNames s.inputs
  let requiredReadOnly := frame.formals.zipIdx.filterMap fun (f,i) =>
    if ordinary.contains f.name then some i else none
  let logical : Source.LogicalCall := {
    inputPaths? := inputPaths? s.inputs
    edits := (s.inputs.filter (·.mode == "edit")).map Parameter.name
    consumed := s.taken.map Parameter.name
    defaults? := inputDefaults? s.declared
    success := s.outputs.map Parameter.name, failure := s.failure }
  {frame with requiredReadOnly, logical := some logical}

end Schema
end Vive.Surface.Frame.Logical
