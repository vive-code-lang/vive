-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Vacant.Model
import ViveProofs.Libraries.BTree.Insert.Map.Strict

namespace ViveProofs.Libraries.BTree.Insert.Vacant

open Vive.Core Reference Library IndexedSort

def code (leaf search : String) : List Instr :=
  [.step (.unpack 0 [2, 3, 4, 5]) 1 1,
   .step (.cmp .eq (.reg 3) (.lit 0)) 15 2,
   .step (.borrow 7 2 ⟨false,[1]⟩) 3 3,
   .step (.slen 6 7) 4 4,
   .step (.drop 7) 5 5,
   .step (.borrow 9 2 ⟨false,[1]⟩) 6 6,
   .step (.scap 8 9) 7 7,
   .step (.drop 9) 8 8,
   .step (.cmp .lt (.reg 6) (.reg 8)) 9 15,
   .step (.borrow 11 2 ⟨false,[0]⟩) 10 10,
   .step (.load 10 11 (.reg 3)) 11 20,
   .step (.drop 11) 12 12,
   .step (.cmp .lt (.reg 10) (.lit 9)) 13 15,
   .step (.call leaf [] [2, 3, 4, 5, 1] []) 14 17,
   .jump 16,
   .step (.call search [] [2, 5, 1] []) 16 17,
   .ret true,
   .step (.set 3 (.lit 0)) 18 18,
   .step (.pack 0 [2, 3, 4, 5]) 19 19,
   .ret false,
   .step (.endLoans [11]) 17 17]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  add : Target p
  retry : Target p
  body : Body q (code add.name retry.name) 9
  leaf : Leaf.Layout p add.proc
  search : Map.Layout p retry.proc key .strict

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let a ← target p q 13
  let b ← target p q 15
  let body ← body? q (code a.name b.name) 9
  Layout.mk a b body.down <$> Leaf.inspect p a.proc <*> Map.inspect p b.proc key .strict

def opened (x : Entry.Needle v) (a i : Nat) (val : Value) (s : Bank) :=
  let s := ((s.set 0 none).set 1 (some val)).set 2 (some v.object)
  ((s.set 3 (reg a)).set 4 (reg i)).set 5 (some x.needle)

def added (out : Arena) (s : Bank) := ((s.set 2 (some out.object)).set 5 none).set 1 none

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (pc : Nat) (patch : Bank → Bank) (P : Post) :=
  ∀ s, At p pol q 12 pc m (patch s) P

end ViveProofs.Libraries.BTree.Insert.Vacant
