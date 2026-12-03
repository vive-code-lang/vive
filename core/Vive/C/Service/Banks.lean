-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Frame

/-!
# Private bank identities in a C service

The count is a size_t supplied by the emitted site. An atomic reservation adds
it to the shared 64-bit counter and returns the old value. A launched pair
stores the remaining count and first identity in its shared frame. Each arm
runs claim with that frame locked before it calls its worker. A conditional
launch that fails to start never claims its range.
-/
namespace Vive.C.Service.Banks

abbrev Table := List Row

def first : UInt64 := (2^63 : Nat).toUInt64

def initial (base : UInt64) (count : Nat) : Table :=
  (List.range count).map fun i => {bank := base+i.toUInt64,word := some 0}

theorem public_rows (n : Nat) : initial 0 n = Row.initial n := by
  simp [initial,Row.initial]

def enter (args : Table) (count : Nat) (next : UInt64) : Table × UInt64 :=
  (args ++ initial next count, next + count.toUInt64)

structure Pair where
  pending : Nat
  first : UInt64 := 0
  deriving DecidableEq, Repr

def Pair.claim (p : Pair) (next : UInt64) : Pair × UInt64 :=
  if p.pending = 0 then (p,next)
  else (⟨0,next⟩, next+p.pending.toUInt64)

/-- After the first claim the sibling sees the same base even if descendants
    and other tasks have since reserved further ranges. -/
theorem Pair.again (p : Pair) (next later : UInt64) :
    (p.claim next).1.claim later = ((p.claim next).1,later) := by
  by_cases h : p.pending = 0 <;> simp [claim,h]

def fork (left right : Table) (l r : Nat) (next : UInt64) : Table × Table × UInt64 :=
  let (claimed,after) := Pair.claim ⟨l+r,0⟩ next
  (left ++ initial claimed.first l, right ++ initial (claimed.first+l.toUInt64) r, after)

theorem fork_entries (left right : Table) (l r : Nat) (next : UInt64) :
    fork left right l r next =
      let first := enter left l next
      let second := enter right r first.2
      (first.1,second.1,second.2) := by
  by_cases empty : l+r = 0
  · obtain ⟨rfl,rfl⟩ : l = 0 ∧ r = 0 := by omega
    simp [fork,Pair.claim,enter,initial]
  · simp [fork,Pair.claim,enter,empty,UInt64.ofNat_add,UInt64.add_assoc]

def swap (rows : Table) (src dst : Nat) : Except String Table := do
  let some a := rows[src]? | throw "source bank is out of range"
  let some b := rows[dst]? | throw "destination bank is out of range"
  return (rows.set src b).set dst a

/-- Snapshot the rows referenced by the callee's pointer arguments. -/
def gather (rows : Table) (actuals : List Nat) : Except String Table :=
  actuals.mapM fun i => do
    let some r := rows[i]? | throw "argument bank is out of range"
    return r

/-- Read back the formal prefix at its original caller positions. Private
    rows that did not move to the formal prefix expire with the activation. -/
def publish (rows : Table) (actuals : List Nat) (returned : Table) : Table :=
  (actuals.zip returned).foldl (fun rs (i,row) => rs.set i row) rows

end Vive.C.Service.Banks
