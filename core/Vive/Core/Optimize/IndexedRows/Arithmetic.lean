-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.IndexedRows
open IR (Arg Bin)

/-- On the successful path of one lap, the slot is at most
    `row * stride + offset`. A lane can vary independently inside its row. -/
structure Bound where
  stride : Nat
  offset : Nat
  lane : Bool := false
  deriving Inhabited

def Bound.limit (b : Bound) (row : Nat) := row*b.stride+b.offset

def Bound.keep (b : Bound) : Option Bound :=
  if b.stride < UInt64.size && b.offset < UInt64.size then some b else none

def Bound.add (a b : Bound) : Bound :=
  ⟨a.stride+b.stride, a.offset+b.offset, a.lane || b.lane⟩

def Bound.scale (b : Bound) (k : Nat) : Bound :=
  ⟨b.stride*k, b.offset*k, b.lane⟩

inductive Capacity where
  | bytes (view : Nat)
  | word (bound : Arg)
  deriving BEq

structure Need where
  capacity : Capacity
  stride : Nat
  deriving BEq

abbrev Facts := Array (Option Bound)

namespace Facts

def bound (facts : Facts) : Arg → Option Bound
  | .lit n => some ⟨0,n.toNat,false⟩
  | .reg i => (facts[i]?).join

def product (facts : Facts) (x : Arg) (n : UInt64) : Option Bound := do
  (← bound facts x).scale n.toNat |>.keep

def arithmetic (facts : Facts) : Bin → Arg → Arg → Option Bound
  | .add, x, y => do ((← bound facts x).add (← bound facts y)).keep
  | .mul, x, .lit n | .mul, .lit n, x => product facts x n
  | .shl, x, .lit n => do ((← bound facts x).scale (2^(n.toNat%64))).keep
  | .band, _, .lit n | .band, .lit n, _ => some ⟨0,n.toNat,true⟩
  | _, _, _ => none

end Facts

def Bound.cover (b : Bound) (width : Nat) (cap : Capacity) : Option Need :=
  if 0 < b.stride ∧ b.offset+width ≤ b.stride then some ⟨cap,b.stride⟩ else none

end Vive.Core.IndexedRows
