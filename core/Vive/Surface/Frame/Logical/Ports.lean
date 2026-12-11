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
  known : PlaceTable
  indexed : known = indexPlaces declared

structure ExitTypes where
  defaults : PlaceTypes
  known : PlaceTable

def ExitTypes.contains (types : ExitTypes) (n : String) :=
  types.known.contains n || types.defaults.named.contains n

def typeSuffix (next : String) := ["<","[","@"].contains next

def groupResult (known : PlaceTable) (s : Cursor) : Bool :=
  match memberPath s with
  | .ok path t => !t.tokens[t.pos]?.any (typeSuffix ·.text) && (known.member? path).isSome
  | _ => false

/-- A declared place wins over a bare type name. Constructed types cannot
    name places, and a list or annotated group still names its results. -/
@[inline] def arrowType (stop : List String) (types : ExitTypes) : Parse Bool := do
  let first := (← Surface.peek).text
  let next := (← Surface.peekAt 1).text
  let s ← get
  return first == "&" || typeSuffix next || (next == "." && !groupResult types.known s) ||
    (stop.contains next && !types.contains first &&
      (first.front.isUpper || (Core.TypeExpr.builtinAtom first).isSome))

def results (types : ExitTypes) : Parse (List Parameter) := do
  let t ← Surface.peek
  if t.text == "=>" then
    let some ty := types.defaults.lookup anonymousResult | Surface.syntaxError t "an anonymous result needs a default place type"
    return [{name := anonymousResult, ty}]
  let arrow ← Surface.accept "->"
  let stop := ["!","=","<eof>"]
  let typed ← if ← Surface.accept ":" then pure true else if arrow then arrowType stop types else pure false
  if typed then
    let ty ← typeWord ("," :: stop)
    return [{name := anonymousResult, ty}]
  unless arrow do return []
  if stop.contains (← Surface.peek).text then return []
  let required ← parameterGroup stop (.results types.known) types.defaults
  unless ← Surface.accept "," do return required
  return required ++ (← parameters stop (.suffix types.known) types.defaults)

/-- A refusal can reuse a success place or taken input. A trailing
    type also annotates fresh names earlier in the group. -/
def failureFields (types : ExitTypes) (outputs : List Parameter)
    (names : List String) (ty : Option String) : List FailurePlace :=
  let last := names.getLast?
  names.map fun n =>
    let declared := ty.isSome && last != some n &&
      (types.contains n || outputs.any (·.name == n))
    (n,if declared then none else ty)

def failureGroup (types : ExitTypes) (outputs : List Parameter) : Parse (List FailurePlace) := do
  let names ← parameterNames ["=","<eof>"] (.results types.known)
  let ty ← annotation ["=","<eof>"]
  discard <| Surface.accept ","
  return failureFields types outputs names ty

def failures (types : ExitTypes) (outputs : List Parameter) : Parse (List FailurePlace) := do
  unless ← Surface.accept "!" do return []
  let read := failureGroup types outputs
  let first ← read
  let rest ← Parser.manyWhile (fun t => !["=","<eof>"].contains t.text) read
  return first ++ rest.toList.flatten

def readExits (defaults : PlaceTypes) (declared : List Parameter) : Parse Ports := do
  let known := indexPlaces declared
  let types : ExitTypes := ⟨defaults,known⟩
  let outputs ← results types
  return ⟨declared,outputs,← failures types outputs,known,rfl⟩

def readPorts (defaults : PlaceTypes) : Parse Ports := do
  let declared ← parameters [")"] .inputs defaults
  Surface.expect ")"
  readExits defaults declared

end Vive.Surface.Frame.Logical
