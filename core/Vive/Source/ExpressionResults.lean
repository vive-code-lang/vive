-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Postorder
import Vive.Source.FrameSource
import Vive.Surface.Frame.Statements

namespace Vive.Source

abbrev ProcedureIndex := Std.HashMap String Surface.Frame.Callable

structure ExpressionTypes where
  headers : Bodies.Headers
  calls : ProcedureIndex
  deriving Inhabited

def FrameSource.typed (s : FrameSource) (results : ExpressionTypes) (pending : List Nat := []) :=
  {s with headers := results.headers, scope.calls.own := results.calls, inferred := pending}

/-- Visit possible local producers first. This order is only a hint.
    The lexical resolver decides what each name actually denotes. -/
private def expressionOrder (s : FrameSource) : Except String (List Nat) := do
  let _ :: _ :: _ := s.inferred | return s.inferred
  let names := Std.HashMap.ofList (s.inferred.map fun row =>
    (Targets.name s.headers[row]!.declaration.procedure.get!.name, row))
  let (rows,_) ← Analysis.Postorder.ofRoots s.inferred fun row => do
    let h := s.headers[row]!
    let ts := h.expression
    let mut deps := []
    for i in [:ts.size] do
      let t := ts[i]!
      let local? := if t.text == "." then do
        let next ← ts[i+2]?
        guard (next.text == "(" || next.text == "<")
        let receiver ← ts[i-1]?
        let method ← ts[i+1]?
        let x ← h.inputs.find? (·.name == receiver.text)
        names[← s.scope.calls.methodTarget? method.toSite x.ty method.text]?
      else if h.qualifier.isEmpty then names[t.text]?
      else names[h.qualifier ++ t.text]? <|> names[t.text]?
      if let some dep := local? then deps := dep :: deps
    return deps.reverse
  return rows

private def size (sources : List (String × FrameSource)) :=
  sources.foldl (fun count (_,s) => count + s.inferred.length) 0

/-- Only private expression bodies wait for lexical interfaces. Publish a
    resolved result to its own file and to literals in its exported templates.
    Retry remaining calls while the dependency set shrinks. -/
def resolveExpressions (imports : String → FrameInterface) (pending : List (String × FrameSource))
    (done : List (String × ExpressionTypes) := []) (templates : Option ProcedureIndex := none) :
    Except String (List (String × ExpressionTypes) × Option ProcedureIndex) := do
  let mut templates := templates
  let mut done := done
  let mut next := []
  let mut reason := ""
  for (file,s) in pending do
    let env := (imports file).includeProvider s.localScope
    let sites := (s.expansion.map (·.sites)).getD #[]
    let tables := env.tables.insertMany s.privateTables
    let calls := Surface.Frame.Logical.bodyCalls env.calls sites
    let mut calls := {calls with privateCalls := templates.getD calls.privateCalls}
    let mut headers := s.headers
    let mut rest := []
    for row in ← expressionOrder s do
      let h := headers[row]!
      match h.inferExpression file env.shapes calls tables env.codes with
      | .error e =>
        rest := row :: rest
        reason := (s.expansion.map (·.locateError (some file) e)).getD e
      | .ok ty =>
        let h := h.withResultType ty
        let d := h.declaration
        let proc := d.procedure.get!
        let n := Targets.name proc.name
        let c := {calls.own[n]! with frame := proc.frame,origin.content := d.header.content}
        calls := calls.insert n c
        headers := headers.modify row fun _ => h
        if let some id := (calls.definitions[file]?).bind (·.procedures[n]?) then
          calls := {calls with privateCalls := calls.privateCalls.insert id c}
          templates := some calls.privateCalls
    let types := ExpressionTypes.mk headers calls.own
    if rest.isEmpty then done := (file,types) :: done
    else next := (file,s.typed types rest) :: next
  if next.isEmpty then return (done,templates)
  if size next < size pending then resolveExpressions imports next done templates
  else throw reason
termination_by size pending

def FrameSource.inferResults (s : FrameSource) (file : Option String) (imports : FrameInterface) :
    Except String FrameSource := do
  if s.inferred.isEmpty then return s
  let (done,_) ← resolveExpressions (fun _ => imports) [(file.getD "<source>",s)]
  return s.typed done.head!.2

end Vive.Source
