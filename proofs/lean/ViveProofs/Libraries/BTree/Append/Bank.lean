-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Code

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort

def base (res : Arena) (dst : Dense) (bank : Bank) : Bank
  | 0 | 1 => none
  | 12 => res.nodes.slot
  | 13 => some dst.entries
  | 14 => res.links.slot
  | 15 => reg res.root
  | 16 => word res.topNode
  | 17 => word res.freeNode
  | 18 => word res.top
  | 19 => word res.free
  | 37 => word 0
  | k => bank k

def recSlot (right : Bool) := if right then 11 else 10
def pairSlot (right : Bool) := if right then 25 else 24

def side (right : Bool) (s : Side v i) (item : Option Value) (b : Bank) : Bank := fun k =>
  let start := if right then 38 else 30
  if k=recSlot right then none
  else if k=pairSlot right then item
  else if start ≤ k ∧ k < start+7 then s.fields[k-start]? else b k

def bank (res : Arena) (dst : Dense) (a : Side v i) (b : Side w j) (left right : Option Value) (s : Bank) :=
  side true b right (side false a left (base res dst s))

/-- The same transfer occurs on entry, after emitting the lesser key,
    and while draining the surviving input. -/
inductive Fetch where
  | first | second | nextLeft | nextRight | drainLeft | drainRight

namespace Fetch

def right : Fetch → Bool
  | .first | .nextLeft | .drainLeft => false
  | .second | .nextRight | .drainRight => true

def pc : Fetch → Nat
  | .first => 29
  | .second => 33
  | .nextLeft => 52
  | .nextRight => 44
  | .drainLeft => 69
  | .drainRight => 63

def full : Fetch → Nat
  | .first => 33
  | .second | .nextLeft | .nextRight => 38
  | .drainLeft => 73
  | .drainRight => 67

def empty : Fetch → Nat
  | .first => 63
  | .second | .nextRight => 73
  | .nextLeft => 67
  | .drainLeft | .drainRight => 75

end Fetch

end ViveProofs.Libraries.BTree.Append
