-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Request

/-!
# A counted source loop with iteration-local duties

The initial phase evaluates the prefix and captures the exclusive
endpoint. Each visit binds the current index, runs the lexical body,
and either exits the loop or carries the next index and live bindings
to the next visit. Before advancing, each iteration-local owner must
have left the pending stack. Propagation and traps use the current
stack at the point of failure, as in the ordinary body reader.

A proposed placement gives coordinates for the live bindings at the
loop head. The source reader uses only these coordinates and the
resolved declaration. Every transfer to these coordinates is checked
against the allocated worker at the initial and repeating edges.
-/
namespace Vive.Compiler.Correspondence.Marked.Counted
open Core Body

structure Positions where
  index : Nat
  endpoint : Nat
  locals : List Nat

private structure Local where
  name : Surface.Token
  slot : Nat
  grant? : Option Bool

private structure Loop where
  before : List Surface.Stmt
  name : Surface.Token
  limit : Surface.Expr
  body : List Surface.Stmt
  rest : List Surface.Stmt

private def split : List Surface.Stmt → Result Loop
  | [] => throw "requires a counted statement in the outer block"
  | .count n end_ xs :: after => pure ⟨[],n,end_,xs.toList,after⟩
  | x :: xs => do
    let loop ← split xs
    return {loop with before := x :: loop.before}

private def locals (c : Expression.Source) (params : Array Surface.ParamDecl)
    (before : List Surface.Stmt) (positions : Positions) : Result (List Local) := do
  let mut out := []
  for (param, slot) in params.zipIdx do
    let ty := c.fn.params[slot]!.2
    let grant? := if c.types.isResource ty then some (param.mode == .view) else none
    out := ⟨param.name,slot,grant?⟩ :: out
  for (st, i) in before.zipIdx do
    let .bind name _ _ := st | throw "requires local bindings before the loop"
    let some slot := positions.locals[i]? | throw s!"missing location for '{name.text}'"
    out := ⟨name,slot,none⟩ :: out
  return out.reverse

private def load (bindings : List Local) : Body.Action Unit := do
  for l in bindings do
    match l.grant? with
    | some access => grant l.name access (.input l.slot)
    | none => bindName l.name (.atom (.input l.slot))

private def capture (l : Local) : Body.Action Binding := do
  match ← lookup l.name.text, l.grant? with
  | .atom value, none => return ⟨l.slot,value⟩
  | .grant key, some view =>
    let some saved := (← current).grants[key]? | missing "missing incoming grant"
    unless saved.borrowed == view do missing "grant mode changed"
    return ⟨l.slot,saved.value⟩
  | _, _ => missing s!"unsupported carried value '{l.name.text}'"

private def again (pos : Positions) (bindings : List Local) (index end_ : Atom) : Body.Action Unit := do
  unless (← current).pending.isEmpty do missing "live owner at the loop head"
  let values ← bindings.mapM capture
  let inputs := ⟨pos.index,index⟩ :: ⟨pos.endpoint,end_⟩ :: values
  ⟨fun _ _ => .stop (.again inputs)⟩

structure Plan where
  cursor : Cursor
  initial : Procedure
  round : Procedure

def Plan.phase (plan : Plan) (initial : Bool) := if initial then plan.initial else plan.round

private def visit (c : Expression.Source) (loop : Loop) (pos : Positions) (bindings : List Local) : Body.Action Unit := do
  load bindings
  let index := Atom.input pos.index
  let stop := Atom.input pos.endpoint
  if ← test ⟨.lt,index,stop⟩ then
    inScope do
      bindName loop.name (.atom index)
      block c loop.body
    let motion := (← current).motion
    proceed .ordinary
    unless motion == .finish do again pos bindings (Cursor.advance index) stop
  block c loop.rest

def read (c : Expression.Source) (records : List Record) (pos : Positions) : Result Plan := do
  let .function fn := c.fn.decl.value | throw "requires a function"
  let .statements stmts := fn.body | throw "requires a statement body"
  let .result good bad := c.fn.result | throw "requires a scalar Result"
  discard <| domain c.types good
  discard <| domain c.types bad
  let loop ← split stmts.toList
  let some info := c.fn.exprs[loop.limit.site.key]? | throw "missing endpoint type"
  if (← domain c.types info.type).signed then throw "requires a nonnegative endpoint"
  let bindings ← locals c fn.params loop.before pos
  let start := do
    entry c fn.params
    block c loop.before
    let stop ← word (← eval c loop.limit)
    again pos bindings (.literal 0) stop
  let phase := fun (body : Body.Action Unit) =>
    Procedure.mk ⟨fn.params.size,fn.params.size+1⟩ (body.run {records} fun _ _ => .unsupported "body without return")
  return ⟨⟨pos.index,pos.endpoint⟩,phase start,phase (visit c loop pos bindings)⟩

end Vive.Compiler.Correspondence.Marked.Counted
