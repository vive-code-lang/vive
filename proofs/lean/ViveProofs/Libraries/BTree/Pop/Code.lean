-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Extreme.Worker
import ViveProofs.Libraries.BTree.Pages.TransferSlot
import ViveProofs.Libraries.BTree.Header

namespace ViveProofs.Libraries.BTree.Pop

open Vive.Core Reference Library IndexedSort Pages

def rank (last : Bool) (v : Arena) := if last then v.n-1 else 0

inductive Outcome (v : Arena) (last : Bool) : Bool → Arena → Prop where
  | empty (zero : v.n=0) : Outcome v last false v
  | taken (erase : Taken v out (rank last v)) : Outcome v last true out

def item (set last : Bool) (v : Arena) := if set then v.key (rank last v) else v.pair (rank last v)
def fields (set : Bool) (v : Arena) (x : Option Value) := #[some (if set then v.set else v.object),x]

def post (set last : Bool) (v : Arena) (m : Memory) : Post := fun b ys after =>
  ∃ u, ys=fields set u (if b then some (item set last v) else none) ∧ after=m ∧ Outcome v last b u

namespace End

def code (extreme take : String) : List Instr :=
  [.step (.unpack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 1 1,
   .step (.slen 11 4) 2 2,
   .step (.cmp .eq (.reg 11) (.lit 0)) 3 5,
   .step (.pack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 4 4,
   .ret false,
   .step (.call extreme [] [3, 6, 1, 8, 12] []) 6 9,
   .step (.call take [] [3, 5, 4, 6, 8, 10, 12, 2] []) 7 9,
   .step (.pack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 8 8,
   .ret true,
   .step (.pack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 10 10,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  get : Target p
  take : Target p
  descend : Extreme.Layout p get.proc
  pop : TakeSlot.Layout p take.proc
  body : Body q (code get.name take.name) 10

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 5
  let b ← target p q 6
  return ⟨a,b,← Extreme.inspect p a.proc,← TakeSlot.inspect p b.proc,(← body? q (code a.name b.name) 10).down⟩

def args (v : Arena) (last : Bool) (x : Option Value) := #[some v.object,reg last.toNat,x]
def post (v : Arena) (last : Bool) (m : Memory) : Post := fun b ys after =>
  ∃ u, ys=args u last (if b then some (v.pair (rank last v)) else none) ∧ after=m ∧ Outcome v last b u

end End

end ViveProofs.Libraries.BTree.Pop
