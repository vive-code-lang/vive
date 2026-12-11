-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.State

/-!
# Calls between scalar workers

A direct call passes scalar values and addresses of scalar objects.
The callee has an independent local frame. A pointer parameter names
one object of the suspended caller. The profile permits no other
observer of those objects during the call, requires separate pointer
arguments, and excludes pointer escape. We represent each borrowed
cell in the callee frame for the duration of the call and restore it
to its address on either return.
-/
namespace Vive.C.Scalar

/-- C evaluates a value argument and applies the parameter conversion.
    A pointer argument transfers an object with its existing contents.
    Passing its address does not read an uninitialized value. -/
def Actual.pass (arg : Actual) (formal : Variable) (addr : Address) (store : Store) : Option Cell := do
  guard (arg.pointer == formal.pointer)
  let cell ← store (addr arg.place)
  if arg.pointer then
    guard (cell.ty == formal.ty && cell.writable)
    return cell
  return ⟨formal.ty, some (formal.ty.convert (← cell.contents)),true⟩

def Invocation.transferred (call : Invocation) (formals : List Variable) (addr : Address) (store : Store) : Store :=
  fun i => do (← call.args[i]?).pass (← formals[i]?) addr store

def Invocation.separate (call : Invocation) (addr : Address) :=
  ((call.args.filter (·.pointer)).map (addr ·.place)).Nodup

instance (call : Invocation) (addr : Address) : Decidable (call.separate addr) :=
  inferInstanceAs (Decidable (List.Nodup _))

abbrev ArgumentReader := Invocation → List Variable → Address → Store → Store

/-- Parameter bindings must be defined, with distinct restricted objects. -/
abbrev Invocation.accepts (call : Invocation) (formals : List Variable) (addr : Address) (store : Store)
    (supply : ArgumentReader := Invocation.transferred) :=
  call.separate addr ∧ call.args.length = formals.length ∧
    ∀ i ∈ List.range formals.length, (supply call formals addr store i).isSome

def Invocation.enter (call : Invocation) (formals : List Variable) (fresh : Store)
    (addr : Address) (store : Store) (supply : ArgumentReader := Invocation.transferred) : Option Store :=
  if call.accepts formals addr store supply then
    some (fun i => if i < formals.length then supply call formals addr store i else fresh i)
  else none

def Invocation.referent (call : Invocation) (addr : Address) (cell : Nat) : Option Nat :=
  call.args.findIdx? fun arg => arg.pointer && addr arg.place == cell

def Invocation.restore (call : Invocation) (addr : Address) (caller child : Store) : Store :=
  fun i => match call.referent addr i with
    | some j => child j
    | none => caller i

end Vive.C.Scalar
