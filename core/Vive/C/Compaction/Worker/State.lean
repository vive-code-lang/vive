-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Syntax

/-! Values of the C places used by cursor workers. The elements can
contain owners. A slice retains the address of its first element
when its length is positive. -/
namespace Vive.C.Compaction
open Scalar (Place Expr)

structure View (α : Type) where
  first : Option (Address α)
  len : Nat

def Buffer.empty : Buffer α := ⟨0,fun _ => none,0,0⟩

def Cursor.count (c : Cursor α) := c.storage.len - c.read

def Cursor.view (c : Cursor α) (start count : Nat) : Option (View α) :=
  if start ≤ c.count ∧ c.read+start ≤ c.storage.len ∧ count ≤ c.storage.len - (c.read + start) then
    some ⟨if count = 0 then none else some ⟨c.storage,c.read+start⟩,count⟩
  else none

inductive Local (α : Type) where
  | cursor (c : Cursor α)
  | buffer (b : Buffer α)
  | item (x : α)
  | pointer (addr : Address α)
  | word (n : UInt64)
  | reference (p : Place)
  | view (v : View α)

abbrev State (α : Type) := Place → Option (Local α)

def State.write (s : State α) (p : Place) (v : Local α) : State α :=
  fun q => if q = p then some v else s q

@[simp] theorem State.here (s : State α) : s.write p x p = some x := by simp [write]

@[simp] theorem State.away (s : State α) (apart : q ≠ p) : s.write p x q = s q := by simp [write,apart]

def position (s : State α) : Expr → Option Nat
  | .literal .u64 x => if 0 ≤ x ∧ x < 2^64 then some x.toNat else none
  | .load (.outer p) | .cast .u64 (.load (.outer p)) => do
    let .word n ← s p | none
    return n.toNat
  | _ => none

def State.cursor (s : State α) (p : Place) : Option (Cursor α) :=
  match s p with | some (.cursor c) => some c | _ => none

def Transfer.inputs (t : Transfer) (s : State α) : Option (NativeCall α) := do
  match t.move with
  | .start n =>
    let .buffer b ← s t.item | none
    return .start b (← position s n)
  | .stop _ => return .stop (← s.cursor t.cursor)
  | .next .. => return .next (← s.cursor t.cursor)
  | .nextBack .. => return .nextBack (← s.cursor t.cursor)
  | .keep .. =>
    let .item x ← s t.item | none
    return .keep (← s.cursor t.cursor) x
  | .last .. => return .last (← s.cursor t.cursor)

def Transfer.write (t : Transfer) (s : State α) : NativeReply α → State α
  | .refused => s
  | .opened c | .kept c => s.write t.cursor (.cursor c)
  | .closed b => s.write t.item (.buffer b)
  | .taken c x => (s.write t.cursor (.cursor c)).write t.item (.item x)
  | .borrowed p => s.write t.item (.pointer p)

def Block.apply (b : Block) (s : State α) : Option (String × State α) := do
  let (label,out) ← b.run (← b.inputs s)
  return (label,b.write s out)

/-- Dereference a local pointer to a cursor field. Parameter pointees
are the initial places supplied by the caller. -/
def State.loadCursor (s : State α) (p : Place) : Option (Cursor α) := do
  if let .deref ref := p then
    if let some (.reference loc) := s ref then return ← s.cursor loc
  s.cursor p

structure Operands where
  first : Place
  second : Place
  deriving DecidableEq, Repr

/-- Pass both parameter pointees, including an uninitialized destination,
when entering a helper or restoring its caller. -/
def Operands.copy (from_ to_ : Operands) (src dst : State α) : State α :=
  fun p => if p = to_.first then src from_.first else if p = to_.second then src from_.second else dst p

end Vive.C.Compaction
