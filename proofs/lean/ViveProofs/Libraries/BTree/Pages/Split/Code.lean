-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.New
import ViveProofs.Libraries.BTree.Pages.Neighbors
import ViveProofs.Libraries.BTree.Pages.Transfer
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree.Pages.Split

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def code (acquire copy shift : String) : List Instr :=
  [.step (.set 19 (.lit 4)) 1 1,
   .step (.call acquire [] [0, 1, 2, 6] []) 2 23,
   .step (.bin .add 7 (.reg 5) (.lit 5)) 3 3,
   .step (.bin .add 9 (.reg 5) (.lit 10)) 4 4,
   .step (.load 8 0 (.reg 9)) 5 23,
   .step (.call copy [] [0, 7, 6, 19, 8] []) 6 23,
   .step (.load 10 0 (.reg 3)) 7 23,
   .step (.bin .add 11 (.reg 3) (.reg 4)) 8 8,
   .step (.cmp .eq (.reg 4) (.reg 10)) 12 9,
   .step (.bin .add 12 (.reg 11) (.lit 1)) 10 10,
   .step (.bin .sub 13 (.reg 10) (.reg 4)) 11 11,
   .step (.call shift [] [0, 11, 12, 13] []) 12 23,
   .step (.bin .add 14 (.reg 11) (.lit 1)) 13 13,
   .step (.bin .add 16 (.reg 5) (.lit 5)) 14 14,
   .step (.load 15 0 (.reg 16)) 15 23,
   .step (.store 0 (.reg 14) (.reg 15)) 16 23,
   .step (.bin .add 17 (.reg 11) (.lit 11)) 17 17,
   .step (.store 0 (.reg 17) (.reg 6)) 18 23,
   .step (.store 0 (.reg 5) (.lit 4)) 19 23,
   .step (.store 0 (.reg 6) (.lit 4)) 20 23,
   .step (.bin .add 18 (.reg 10) (.lit 1)) 21 21,
   .step (.store 0 (.reg 3) (.reg 18)) 22 23,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  acquire : Target p
  copy : Target p
  shift : Target p
  body : Body q (code acquire.name copy.name shift.name) 14
  page : New.Layout acquire.proc
  slice : Slice.Layout p copy.proc
  gap : Shift.Layout p shift.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 1
  let b ← target p q 5
  let c ← target p q 11
  let body ← body? q (code a.name b.name c.name) 14
  Layout.mk a b c body.down <$> New.inspect a.proc <*> Slice.inspect p b.proc <*> Shift.inspect p c.proc

def args (x : Site) (w : Indices) (s : Supply) := #[w.slot,reg s.top,reg s.head,reg x.parent,reg x.pos,reg x.left]

def bank (x : Site) (w : Indices) (s : Supply) (b : Bank) :=
  let b := ((b.set 0 w.slot).set 1 (reg s.top)).set 2 (reg s.head)
  ((b.set 3 (reg x.parent)).set 4 (reg x.pos)).set 5 (reg x.left)

structure Room (w : Indices) (x : Site) : Prop where
  width : w.size < UInt64.size
  root : Extent w x.parent
  left : Extent w x.left
  right : Extent w x.right
  pl : x.parent ≠ x.left
  pr : x.parent ≠ x.right
  lr : x.left ≠ x.right
  low : x.pos ≤ w.map x.parent
  bound : w.map x.parent < 9

def sliced (x : Site) (w v : Indices) :=
  Sliced (New.blank w x.right) v (x.left+5) x.right 4 (w.map (x.left+10))
def shifted (x : Site) (w v t : Indices) := Shifted v t x.point (x.point+1) (w.map x.parent-x.pos)
def promote (x : Site) (w t : Indices) :=
  (t.write (x.point+1) (w.map (x.left+5))).write (x.point+11) x.right
def finish (x : Site) (w t : Indices) :=
  (((promote x w t).write x.left 4).write x.right 4).write x.parent (w.map x.parent+1)

def result (x : Site) (w u : Indices) := ∃ v t, sliced x w v ∧ shifted x w v t ∧ u=finish x w t
def post (x : Site) (w : Indices) (s : Supply) (m : Memory) : Post := fun b ys after =>
  ∃ u, b=true ∧ ys=args x u (s.next w) ∧ after=m ∧ result x w u

end ViveProofs.Libraries.BTree.Pages.Split
