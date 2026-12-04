-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Syntax
import Vive.C.Views.Worker.Variables

/-! Evaluate the emitted preheader, including reads in a group that
    eventually fails its predicate. Each complete group commits the
    last value and advanced cursor. A partial group stays in the
    scalar loop. -/
namespace Vive.C.Views.Lanes
def field (x : UInt8) : Scalar.Lookup := fun obj =>
  if obj == .outer (.name "lv0") then some ⟨octet,some x.toNat,false⟩ else none

/-- The conjunction begins with mask one. Each compound bitwise AND
    retains only the low bit of its operand, even after promotion. -/
def Plan.trial (p : Plan) (x : UInt8) : Option Bool := do
  let results ← p.tests.mapM (·.eval (field x))
  return results.all fun n => n.val % 2 == 1

def Plan.permit (p : Plan) (xs : List UInt8) := (xs.mapM p.trial).map (·.all id)

def samples (d : Descriptor) (heap : Heap) (first : UInt64) : Nat → Option (List UInt8)
  | 0 => some []
  | n+1 => do
    let x ← d.load? heap first
    return x :: (← samples d heap (first+1) n)

/-- Last byte and optional partial reduction are both staged
    until the entire batch passes the predicate. -/
def Plan.keep (p : Plan) (vars : Vars) (s : Slots) (part_ : UInt64) : Option Slots :=
  match p.target with
  | none => some s
  | some dst => do
    let old ← value (lookup vars s) (word dst)
    putWord vars s dst (p.method.combine old part_)

def Plan.commit (p : Plan) (vars : Vars) (s : Slots) (i : UInt64) (last : UInt8) (part_ : UInt64) : Option Slots := do
  let out ← putWord vars s p.last last.toUInt64
  let out ← p.keep vars out part_
  putWord vars out p.range.cursor i

def Plan.iterate (p : Plan) (vars : Vars) (data : Descriptor) (heap : Heap)
    (s : Slots) (i : UInt64) (n : Nat) : Option (Nat × Slots) := do
  let width := p.batch.size n
  if _h : 0 < width ∧ width ≤ n then
    let group ← samples data heap i width
    let part_ ← p.method.subtotal group
    unless ← p.permit group do return (0,s)
    let next := i+width.toUInt64
    let out ← p.commit vars s next (← group.getLast?) part_
    let (k,after_) ← p.iterate vars data heap out next (n-width)
    return (width+k,after_)
  else return (0,s)
termination_by n
decreasing_by omega

def Plan.run (p : Plan) (vars : Vars) (s : Slots) (heap : Heap) : Option (Nat × Slots) := do
  let idx ← value (lookup vars s) (word p.range.cursor)
  let hi ← value (lookup vars s) p.range.limit.expr
  if p.range.test idx hi then
    let data ← getView vars s p.range.source
    let count := p.range.count idx hi data.len
    p.iterate vars data heap s idx count.toNat
  else return (0,s)

end Vive.C.Views.Lanes
