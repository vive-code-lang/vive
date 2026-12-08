-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Ports

/-! Project the declared places into the Core input frame and its two
    completion clauses. New result sites allocate absent formals. -/
namespace Vive.Surface.Frame.Logical

abbrev PlaceTable := Std.HashMap String Parameter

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
  let known := Std.HashMap.ofList (p.declared.map fun x => (x.name,x))
  let errors := p.failure.filterMap (failureParameter defaults known p.outputs)
  let added := (p.outputs ++ errors).filter fun q => !known.contains q.name
  ⟨known,p.declared,p.declared.filter (·.mode != "out"),p.outputs,errors,added,p.failure.map Prod.fst⟩

namespace Schema

def taken (s : Schema) := s.inputs.filter (·.mode == "take")

def allowed (s : Schema) := (s.taken ++ s.declared.filter (·.mode == "out") ++ s.added).map Parameter.name

def successFits (s : Schema) (x : Parameter) :=
  match s.known[x.name]? with
  | some p => ["out","take"].contains p.mode && x.ty == p.ty
  | none => true

def failureFits (s : Schema) (x : Parameter) := !(s.known[x.name]?.any (·.ty != x.ty))

@[specialize] def each (site : Token) (xs : List α) (ok : α → Bool) (problem : α → String) : Parse Unit := do
  if let some x := xs.find? (!ok ·) then Surface.syntaxError site (problem x)

def validate (s : Schema) (site : Token) : Parse Unit := do
  let suffix := s.inputs.dropWhile (·.defaultValue?.isNone)
  each site suffix (·.defaultValue?.isSome) fun p => s!"required input '{p.name}' follows a default"
  each site s.outputs s.successFits fun x => s!"success result '{x.name}' must match a result place or a taken input"
  each site s.errors s.failureFits fun x => s!"conflicting failure type for '{x.name}'"
  unless Vive.allDistinct ((s.declared ++ s.added).map Parameter.name) do Surface.syntaxError site "duplicate parameter or output"
  unless Vive.allDistinct (s.outputs.map Parameter.name) do Surface.syntaxError site "duplicate success output"
  unless Vive.allDistinct s.failure do Surface.syntaxError site "duplicate failure place"
  each site s.failure s.allowed.contains fun f => s!"unknown or already retained failure place '{f}'"

def words (s : Schema) :=
  let retained := s.inputs.filter (·.mode != "take") |>.map Parameter.name
  let formals := s.declared.flatMap fun p =>
    (if p.mode == "val" then ["val"] else []) ++
    [p.name ++ (if p.mode == "out" then "?:" else ":") ++ p.ty]
  let args := formals ++ s.added.map (fun p => p.name ++ "?:" ++ p.ty)
  let clause := fun (xs : List String) => if xs.isEmpty then ["-"] else xs
  let exit := fun (xs : List String) =>
    if retained.length == s.inputs.length then "=" :: xs else clause (retained ++ xs)
  ["in"] ++ clause args ++ ["ok"] ++ exit (s.outputs.map Parameter.name) ++ ["err"] ++ exit s.failure

/-- Read the written frame first. Its anonymous result then occupies one
    vacant slot after the declared parameters, live only on success. -/
def frame (s : Schema) (words : List String) : Except String Source.Signature := do
  if let p :: rest := s.added then
    if p.name == anonymousResult then
      let named := {s with added := rest, outputs := []}
      let sig ← Source.Signature.parse named.words
      let slot := Source.Field.slot {name := p.name, type := some p.ty, live := false}
      return {sig with entry := sig.entry.insertIdx s.declared.length slot,
                       ok := {sig.ok with fields := sig.ok.fields ++ [p.name]}}
  Source.Signature.parse words

def inputDefaults? (ps : List Parameter) : Option (List (String × Int)) :=
  let values := ps.filterMap fun p => p.defaultValue?.map (p.name,·)
  if values.isEmpty then none else some values

def readOnlyNames (inputs : List Parameter) : Std.HashSet String :=
  .ofList ((inputs.filter (·.mode.isEmpty)).map Parameter.name)

def enrich (s : Schema) (frame : Source.Signature) : Source.Signature :=
  let ordinary := readOnlyNames s.inputs
  let requiredReadOnly := frame.formals.zipIdx.filterMap fun (f,i) =>
    if ordinary.contains f.name then some i else none
  let logical : Source.LogicalCall := {
    edits := (s.inputs.filter (·.mode == "edit")).map Parameter.name
    consumed := s.taken.map Parameter.name
    defaults? := inputDefaults? s.declared
    success := s.outputs.map Parameter.name, failure := s.failure }
  {frame with requiredReadOnly, logical := some logical}

end Schema
end Vive.Surface.Frame.Logical
