-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Parameters

/-! The source-level inputs and two exits of a logical procedure. -/
namespace Vive.Surface.Frame.Logical

abbrev FailurePlace := String × Option String

structure Ports where
  declared : List Parameter
  outputs : List Parameter
  failure : List FailurePlace

def resultTypes (defaults : PlaceTypes) (declared : List Parameter) : PlaceTypes :=
  {defaults with named := declared.foldl (fun env p => env.insert p.name p.ty) defaults.named}

/-- A declared place wins over a bare type name. Constructed types cannot
    name places, and a list or annotated group still names its results. -/
def arrowType (stop : List String) (types : PlaceTypes) (first next : String) : Bool :=
  first == "&" || ["<","[",".","@"].contains next ||
    (stop.contains next && !types.named.contains first &&
      (first.front.isUpper || (Core.TypeExpr.builtinAtom first).isSome))

def results (types : PlaceTypes) : Parse (List Parameter) := do
  let t ← Surface.peek
  if t.text == "=>" then
    let some ty := types.defaultType | Surface.syntaxError t "an anonymous result needs a default place type"
    return [{name := anonymousResult, ty}]
  let arrow ← Surface.accept "->"
  let stop := ["!","=","<eof>"]
  if (← Surface.accept ":") || (arrow && arrowType stop types (← Surface.peek).text (← Surface.peekAt 1).text) then
    let ty ← typeWord ("," :: stop)
    return [{name := anonymousResult, ty}]
  unless arrow do return []
  if stop.contains (← Surface.peek).text then return []
  let required ← parameterGroup stop .results types
  unless ← Surface.accept "," do return required
  return required ++ (← parameters stop .suffix types)

/-- A refusal can reuse a success place or taken input. A trailing
    type also annotates fresh names earlier in the group. -/
def failureFields (types : PlaceTypes) (outputs : List Parameter)
    (names : List String) (ty : Option String) : List FailurePlace :=
  let last := names.getLast?
  names.map fun n =>
    let declared := ty.isSome && last != some n &&
      (types.named.contains n || outputs.any (·.name == n))
    (n,if declared then none else ty)

def failureGroup (types : PlaceTypes) (outputs : List Parameter) : Parse (List FailurePlace) := do
  let names ← parameterNames ["=","<eof>"]
  let ty ← annotation ["=","<eof>"]
  discard <| Surface.accept ","
  return failureFields types outputs names ty

def failures (types : PlaceTypes) (outputs : List Parameter) : Parse (List FailurePlace) := do
  unless ← Surface.accept "!" do return []
  let read := failureGroup types outputs
  let first ← read
  let rest ← Parser.manyWhile (fun t => !["=","<eof>"].contains t.text) read
  return first ++ rest.toList.flatten

def readExits (defaults : PlaceTypes) (declared : List Parameter) : Parse Ports := do
  let types := resultTypes defaults declared
  let outputs ← results types
  return ⟨declared,outputs,← failures types outputs⟩

def readPorts (defaults : PlaceTypes) : Parse Ports := do
  let declared ← parameters [")"] .inputs defaults
  Surface.expect ")"
  readExits defaults declared

end Vive.Surface.Frame.Logical
