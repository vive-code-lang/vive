-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.ByteScan

/-- Both scan strategies start at a bounded byte load. The latch strategy also
    admits an equality stop and mutable views; a whole-prefix scan needs a
    strict upper bound and a read-only view. -/
structure Source where
  head : Nat
  cursor : Nat
  limit : Arg
  strict : Bool
  finish : Nat
  body : Nat
  load : Nat
  view : Nat
  readOnly : Bool
  value : Nat
  next : Nat
  short : Nat

def Source.read? (p : CheckedProc) (head : Nat) : Option Source := do
  let (cursor,limit,strict,read,finish) ← match p.code[head]? with
    | some (.step (.cmp .lt (.reg i) limit) yes no) => some (i,limit,true,yes,no)
    | some (.step (.cmp .eq (.reg i) limit) yes no) => some (i,limit,false,no,yes)
    | _ => none
  let load ← p.followJumps? read
  let .step (.byteLoad value view (.reg index) .u8) next short ← p.code[load]? | none
  guard (index == cursor && value != cursor && limit != .reg cursor && limit != .reg value)
  let slot ← p.decl.slots[view]?
  guard slot.ty.isByteView
  return ⟨head,cursor,limit,strict,finish,read,load,view,slot.ty.byteCarrier == .bytes,value,next,short⟩

abbrev stepLimit := (UInt64.size-2).toUInt64

/-- The only optional test before the increment excludes the last word. -/
abbrev Check (p : CheckedProc) (index pc inc : Nat) :=
  pc = inc ∨ ∃ no, p.code[pc]? = some (.step (.cmp .le (.reg index) (.lit stepLimit)) inc no)

def beforeInc (p : CheckedProc) (index pc : Nat) : {inc // Check p index pc inc} :=
  match hit : p.code[pc]? with
  | some (.step (.cmp .le (.reg i) (.lit k)) yes no) =>
    if h : i = index ∧ k = stepLimit then ⟨yes,.inr ⟨no,by simpa [h.1,h.2] using hit⟩⟩
    else ⟨pc,.inl rfl⟩
  | _ => ⟨pc,.inl rfl⟩

def bump? (p : CheckedProc) (cursor pc : Nat) (key := false) : Option Nat := do
  let inc := if key then (beforeInc p cursor pc).val else pc
  let .step (.bin .add dst a b) next _ ← p.code[inc]? | none
  guard (dst == cursor)
  guard (a == .reg cursor && b == .lit 1 || key && b == .reg cursor && a == .lit 1)
  return next

structure Test (α : Type) where
  cmp : Cmp
  bound : α
  byteOnLeft : Bool
  onTrue : Bool

def Test.acceptsWord (t : Test α) (bound byte : UInt64) : Bool :=
  (if t.byteOnLeft then t.cmp.eval byte bound else t.cmp.eval bound byte) == t.onTrue

def testAt? (p : CheckedProc) (pc value : Nat) : Option (Test Arg × Nat × Nat) := do
  let .step (.cmp cmp left right) yes no ← p.code[pc]? | none
  if left == .reg value then return (⟨cmp,right,true,true⟩,yes,no)
  if right == .reg value then return (⟨cmp,left,false,true⟩,yes,no)
  none

/-- Orient a literal comparison so that the first successor is the
    selected edge. The two successors must play distinct roles. -/
@[inline] def literalTest? (p : CheckedProc) (pc value : Nat) (select : Nat → Bool) :
    Option (Test UInt64 × Nat × Nat) := do
  let (test,yes,no) ← testAt? p pc value
  let .lit key := test.bound | none
  let onTrue := select yes
  guard (onTrue != select no)
  let (hit,miss) := if onTrue then (yes,no) else (no,yes)
  return (⟨test.cmp,key,test.byteOnLeft,onTrue⟩,hit,miss)

end Vive.Core.ByteScan
