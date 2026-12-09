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

def results (types : PlaceTypes) : Parse (List Parameter) := do
  let t ← Surface.peek
  if t.text == "=>" then
    let some ty := types.defaultType | Surface.syntaxError t "an anonymous result needs a default place type"
    return [{name := anonymousResult, ty}]
  let arrow ← Surface.accept "->"
  let stop := ["!","=","<eof>"]
  if ← Surface.accept ":" then
    let ty ← typeWord ("," :: stop)
    return [{name := anonymousResult, ty}]
  unless arrow do return []
  if stop.contains (← Surface.peek).text then return []
  let required ← parameterGroup stop .results types
  unless ← Surface.accept "," do return required
  return required ++ (← parameters stop .suffix types)

def failurePlace : Parse FailurePlace := do
  let name ← symbol
  let ty ← annotation ["=","<eof>"]
  discard <| Surface.accept ","
  return (name,ty)

def failures : Parse (List FailurePlace) := do
  unless ← Surface.accept "!" do return []
  let first ← failurePlace
  let rest ← Parser.manyWhile (fun t => !["=","<eof>"].contains t.text) failurePlace
  return first :: rest.toList

def readExits (defaults : PlaceTypes) (declared : List Parameter) : Parse Ports := do
  let outputs ← results (resultTypes defaults declared)
  return ⟨declared,outputs,← failures⟩

def readPorts (defaults : PlaceTypes) : Parse Ports := do
  let declared ← parameters [")"] .inputs defaults
  Surface.expect ")"
  readExits defaults declared

end Vive.Surface.Frame.Logical
