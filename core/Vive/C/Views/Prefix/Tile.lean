-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Prefix.Syntax
import Vive.Core.Optimize.Loops.Lanes.BitTransfer
import Vive.C.Views.Worker.Variables

/-! Load a vector before any store. Each expression has unsigned
    cell width, including the incoming and outgoing broadcasts. -/
namespace Vive.C.Views.Prefix

def Start.seed (s : Start) (first carry : UInt64) : UInt64 :=
  match s with
  | .carry => carry
  | .zero => 0
  | .one => 1
  | .twice => first + first

open Core.Loops.Lanes.Prefix

def Relation.test (c : Relation) (f : Core.IR.Cmp → α → α → β) (z x : α) :=
  if c.swap then f c.cmp x z else f c.cmp z x

def Relation.yes (c : Relation) : UInt64 := if c.invert then 0 else 1
def Relation.no (c : Relation) : UInt64 := if c.invert then 1 else 0
def Relation.eval (c : Relation) (z x : UInt64) := if c.test Core.IR.Cmp.eval z x then c.yes else c.no

def Relation.input (c : Relation) (read : Nat → UInt64) (first : Option UInt64) (j : Nat) : Predicate.Transfer :=
  match first,j with
  | some x,0 => ⟨x,0⟩
  | some x,1 => ⟨c.eval x (read 1),0⟩
  | _,_ => Predicate.sample .u8 (c.eval 0 (read j)) (c.eval 1 (read j))

abbrev Plan.eligible (p : Plan) (i z : UInt64) := p.relation = none ∨ i = 0 ∧ p.start ≠ .carry ∨ z ≤ 1
def Plan.first (p : Plan) (read : Nat → UInt64) (i : UInt64) :=
  if i = 0 ∧ p.start ≠ .carry then some (trim .u8 (read 0)) else none

def Plan.lanes (p : Plan) (read : Nat → UInt64) (i prev : UInt64) : Nat → UInt64 :=
  match p.relation with
  | some c =>
    let pairs := p.vector.spin ⟨0,255⟩ Predicate.Transfer.follow (c.input read (p.first read i)) p.vector.stages.size
    fun j => (pairs j).apply (trim .u8 prev)
  | none =>
    let seed := if i = 0 then p.start.seed (read 0) prev else prev
    p.vector.lane (fun j => if p.negate then -(read j) else read j) seed

abbrev Plan.update (p : Plan) : Core.IR.Bin := if p.negate then .sub else p.vector.op

def Plan.eval (p : Plan) (z x : UInt64) :=
  match p.relation with
  | some c => c.eval z x
  | none => p.update.eval z x

def Plan.mode (p : Plan) : Bool :=
  if p.negate then p.vector.op == .add && p.vector.pad == 0 &&
    (p.start == .carry || p.start == .twice)
  else
    match p.vector.op with
    | .add | .xor | .bor => p.vector.pad == 0 && (p.start == .carry || p.start == .zero)
    | .mul => p.vector.pad == 1 && (p.start == .carry || p.start == .one)
    | _ => false

abbrev Plan.valid (p : Plan) :=
  p.vector.layout = .u8 ∧ p.vector.width = 16 ∧ p.vector.ordered ∧ p.mode = true

def sample (d : Descriptor) (heap : Heap) (i : UInt64) (j : Nat) :=
  ((d.load? heap (i + j.toUInt64)).getD 0).toUInt64

def publish (xs : Nat → UInt64) (d : Descriptor) (heap : Heap) (i : UInt64) : Nat → Option Heap
  | 0 => some heap
  | n+1 => do
    let prior ← publish xs d heap i n
    d.store? prior (i + n.toUInt64) (xs n).toUInt8

def Plan.tiles (p : Plan) (d : Descriptor) (m : Heap) (i prev : UInt64) : Nat → Option (Heap × UInt64 × UInt64)
  | 0 => some (m,i,prev)
  | n+1 => do
    let xs := p.lanes (sample d m i) i prev
    let out ← publish xs d m i 16
    p.tiles d out (i+16) (p.vector.carry xs 0) n

end Vive.C.Views.Prefix
