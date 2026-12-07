-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Operations.Code

/-! A single direct indexed replacement consumes the named
    receiver, the saved subscript and the replacement slot. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits
open Core

abbrev Simple (w : Store) := (w.kind = "array" ∨ w.kind = "buffer") ∧ w.path.selectors = [[]]

structure Dest where
  root : Nat
  index : Index

def Dest.op (d : Dest) (a : Assignment) : Op := .exchange d.root d.index.value.saved a.item

structure Direct (w : Store) (p : Frame.Order.Program) (q : CheckedProc) (a : Assignment) (d : Dest) : Prop where
  slot : Capture.operand p.script w.receiver = .ok (.reg d.root)
  indices : a.indices = [d.index]
  raw : d.index.fields = []
  root : d.root < q.decl.slots.length
  item : a.item < q.decl.slots.length
  separate : d.root ≠ a.item
  read : Operations.Enabled p q a.rhs.ready (d.op a)

def Certified (w : Store) (p : Frame.Order.Program) (q : CheckedProc) (a : Assignment) :=
  Simple w → ∃ d, Direct w p q a d

def direct (w : Store) (p : Frame.Order.Program) (q : CheckedProc) (a : Assignment)
    (table : Thunk (Result (Sites p q))) : Result (PLift (Certified w p q a)) := do
  if other : ¬Simple w then return ⟨fun h => (other h).elim⟩
  match src : Capture.operand p.script w.receiver, fields : a.indices with
  | .ok (.reg i),[x] =>
    let d := Dest.mk i x
    if slots : x.fields = [] ∧ i < q.decl.slots.length ∧ a.item < q.decl.slots.length ∧ i ≠ a.item then
      let ok ← Operations.check p q (← table.get) a.rhs.ready (d.op a)
      return ⟨fun _ => ⟨d,src,fields,slots.1,slots.2.1,slots.2.2.1,slots.2.2.2,ok.down⟩⟩
    else throw "different destination for a resident exchange"
  | _,_ => throw "missing indexed destination"

end Vive.Compiler.Correspondence.Framed.Indexed.Edits
