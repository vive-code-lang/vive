-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Parameters

/-! The source-level inputs and two exits of a logical procedure. -/
namespace Vive.Surface.Frame.Logical

abbrev FailurePlace := String × Option String

def indexPlaces (ps : List Parameter) : PlaceTable :=
  ps.foldl (fun names p => names.insert p.name p) {}

/-- Both exit readers and frame projection share the original declaration index. -/
structure Ports where
  declared : List Parameter
  outputs : List Parameter
  failure : List FailurePlace
  spawn? : Option Bool
  known : PlaceTable
  indexed : known = indexPlaces declared

structure ExitTypes where
  defaults : PlaceTypes
  known : PlaceTable

def ExitTypes.contains (types : ExitTypes) (n : String) :=
  types.known.contains n || types.defaults.named.contains n

def results (types : ExitTypes) : Parse (List Parameter) := do
  let stop := "!" :: headerEnd
  if ← Surface.accept ":" then
    let ty ← typeWord ("," :: stop)
    return [{name := anonymousResult, ty}]
  unless ← Surface.accept "->" do return []
  let required ← parameterGroup stop (.results types.known) types.defaults
  unless ← Surface.accept "," do return required
  return required ++ (← parameters stop (.suffix types.known) types.defaults)

/-- A refusal can reuse a success place or taken input. A trailing
    type also annotates fresh names earlier in the group. -/
def failureFields (types : ExitTypes) (outputs : PlaceTable)
    (names : List String) (ty : Option String) : List FailurePlace :=
  let last := names.getLast?
  names.map fun n =>
    let declared := ty.isSome && last != some n &&
      (types.contains n || outputs.contains n)
    (n,if declared then none else ty)

def failureGroup (types : ExitTypes) (outputs : PlaceTable) : Parse (List FailurePlace) := do
  let names ← parameterNames ("!" :: headerEnd) (.results types.known)
  let ty ← annotation ("!" :: headerEnd)
  discard <| Surface.accept ","
  return failureFields types outputs names ty

def failures (types : ExitTypes) (outputs : List Parameter) : Parse (List FailurePlace) := do
  if (← Surface.peekAt 1).text == "{" then return []
  unless ← Surface.accept "!" do return []
  let success := indexPlaces outputs
  let read := failureGroup types success
  let first ← read
  let rest ← Parser.manyWhile (fun t => !("!" :: headerEnd).contains t.text) read
  return first ++ rest.toList.flatten

def spawnBound : Parse (Option Bool) := do
  unless ← Surface.accept "!" do return none
  Surface.expect "{"
  let allow ← Surface.accept "spawn"
  unless ← Surface.accept "}" do
    let named ← if allow then Surface.accept "," else pure true
    let t ← Surface.peek
    if named && Identifier.valid t.text true then
      let reason := if t.text == "spawn" then "duplicate" else "unknown"
      Surface.parseError t "S_EFFECT" (s!"{reason} effect '{t.text}'. " ++ "Use !{spawn} or !{}")
    Surface.parseError t "S_SYNTAX" "expected !{spawn} or !{}"
  let next ← Surface.peek
  if next.text == "!" then
    Surface.parseError next "S_EFFECT" "declare one spawn bound after any refusal places"
  return some allow

/-- An inline body without a declared success place supplies one unnamed
    result. Its type is independent of any refusal places and spawn bound. -/
def inferredResult (defaults : PlaceTypes) (outputs : List Parameter) : Parse (List Parameter) := do
  if !outputs.isEmpty then return outputs
  let site ← Surface.peek
  unless site.text == "=>" do return []
  return [{name := anonymousResult, ty := (defaults.lookup anonymousResult).getD ""}]

def readExits (defaults : PlaceTypes) (declared : List Parameter) : Parse Ports := do
  let known := indexPlaces declared
  let types : ExitTypes := ⟨defaults,known⟩
  let outputs ← results types
  let failure ← failures types outputs
  let spawn? ← spawnBound
  return ⟨declared,← inferredResult defaults outputs,failure,spawn?,known,rfl⟩

def readPorts (defaults : PlaceTypes) : Parse Ports := do
  let declared ← parameters [")"] .inputs defaults
  Surface.expect ")"
  readExits defaults declared

end Vive.Surface.Frame.Logical
