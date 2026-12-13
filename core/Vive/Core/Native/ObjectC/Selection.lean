-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Command
import Vive.Core.Native.ScalarC.Emission
import Vive.Core.Typing.Operands

namespace Vive.Core.Native.ObjectC
open Vive.C.Objects

def types (e : Emitter) := Typing.env e.graph e.proc.decl default

def declared (e : Emitter) (t : Ty) : Option C.Objects.Layout := do
  let s ← (ObjectShape.ofType e.graph.records t).toOption
  return ⟨e.layout.ctype t,s.layout.size,s.layout.alignment,block s,e.layout.labels t⟩

/-- Operand types and declaration layouts come from the actual
    selected worker. Source and target shapes are checked against
    this environment independently of the statement parser. -/
def context (e : Emitter) (op : Op) : Option Context := do
  let ty := (types e).ty
  match op with
  | .beginPrefix .. | .openPrefix .. | .closePrefix .. | .pushPrefix .. | .popPrefix ..
  | .lend .. | .restore .. => none
  | .reborrow d a =>
    let src := ty a
    let whole := Context.whole (src matches .ref _)
    return match src.referent with
      | .array n _ => whole (.fixed n)
      | .buf _ => whole .initialized
      | .compact elem => whole (.unread (e.layout.ctype elem))
      | _ => .reborrow ((ty d).isExclusiveView != src.isExclusiveView)
  | .fill .. => return .fill
  | .view dst src _ _ opening =>
    let .view _ elem := ty (if opening.mode = .toBytes then src else dst) | none
    return .window (← declared e elem) (e.layout.ctype (ty dst))
  | .project dst src _ _ =>
    let .view _ elem := ty src | none
    return .project (← declared e elem) (e.layout.ctype (ty dst))
  | .read dst .. => return .read (← declared e (ty dst))
  | .write _ _ src _ => return .write (← declared e (ty src)) (← (ScalarC.homes e).place src)

structure Certificate (e : Emitter) (op : Op) (yes no text : String) where
  ctx : Context
  command : Command
  mode : LoadMode
  typed : Typing.Object (types e) op
  format : Inspectable op
  profile : context e op = some ctx
  recovered : recover ctx text = some command
  agrees : expected (ScalarC.homes e) op yes no mode = some command

def certify? (e : Emitter) (op : Op) (yes no text : String) : Option (Certificate e op yes no text) := do
  if typed : Typing.Object (types e) op then
    if format : Inspectable op then
      match profile : context e op with
      | none => none
      | some ctx =>
        match recovered : recover ctx text with
        | none => none
        | some cmd =>
          let ⟨mode,agreement⟩ ← matchCommand? (ScalarC.homes e) op yes no cmd
          return ⟨ctx,cmd,mode,typed,format,profile,recovered,agreement⟩
    else none
  else none

def rendered (e : Emitter) (pc : Nat) (op : Op) (yes no : Nat) : Result String := do
  let stmt ← Instructions.emitOp e [] pc (.object op) yes no .ordinary
  return C.Statement.renderLines [stmt]

structure Emission (e : Emitter) (pc : Nat) (op : Op) (yes no : Nat) where
  text : String
  issued : rendered e pc op yes no = .ok text
  certificate : Certificate e op (C.label yes) (C.label no) text

def inspect? (e : Emitter) (pc : Nat) (op : Op) (yes no : Nat) : Option (Emission e pc op yes no) :=
  match h : rendered e pc op yes no with
  | .error _ => none
  | .ok text => do
    let cert ← certify? e op (C.label yes) (C.label no) text
    return ⟨text,h,cert⟩

end Vive.Core.Native.ObjectC
