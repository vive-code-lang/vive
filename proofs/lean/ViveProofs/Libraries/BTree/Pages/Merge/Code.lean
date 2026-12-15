-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Transfer
import ViveProofs.Libraries.BTree.Pages.Site
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree.Pages.Merge

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def code (slice shift : String) : List Instr :=
  [.step (.set 17 (.lit 4)) 1 1,
   .step (.bin .add 6 (.reg 1) (.reg 2)) 2 2,
   .step (.bin .add 7 (.reg 3) (.lit 5)) 3 3,
   .step (.bin .add 9 (.reg 6) (.lit 1)) 4 4,
   .step (.load 8 0 (.reg 9)) 5 20,
   .step (.store 0 (.reg 7) (.reg 8)) 6 20,
   .step (.bin .add 10 (.reg 3) (.lit 5)) 7 7,
   .step (.bin .add 12 (.reg 4) (.lit 10)) 8 8,
   .step (.load 11 0 (.reg 12)) 9 20,
   .step (.call slice [] [0, 4, 10, 17, 11] []) 10 20,
   .step (.store 0 (.reg 3) (.lit 9)) 11 20,
   .step (.load 14 0 (.reg 1)) 12 20,
   .step (.bin .sub 13 (.reg 14) (.lit 1)) 13 13,
   .step (.bin .add 15 (.reg 6) (.lit 1)) 14 14,
   .step (.bin .sub 16 (.reg 13) (.reg 2)) 15 15,
   .step (.call shift [] [0, 15, 6, 16] []) 16 20,
   .step (.store 0 (.reg 1) (.reg 13)) 17 20,
   .step (.store 0 (.reg 4) (.reg 5)) 18 20,
   .step (.set 5 (.reg 4)) 19 19,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  slice : Target p
  shift : Target p
  s : Slice.Layout p slice.proc
  t : Shift.Layout p shift.proc
  body : Body q (code slice.name shift.name) 12

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let s ← target p q 9
  let t ← target p q 15
  return ⟨s,t,← Slice.inspect p s.proc,← Shift.inspect p t.proc,(← body? q (code s.name t.name) 12).down⟩

def down (x : Site) (w : Indices) := w.write (x.left+5) (x.slot w)
def full (x : Site) (v : Indices) := v.write x.left 9
def close (x : Site) (w t : Indices) (free : Nat) := (t.write x.parent (w.map x.parent-1)).write x.right free

def args (x : Site) (w : Indices) (free : Nat) :=
  #[w.slot,reg x.parent,reg x.pos,reg x.left,reg x.right,reg free]

def bank (x : Site) (w : Indices) (free : Nat) (s : Bank) :=
  let s := ((s.set 0 w.slot).set 1 (reg x.parent)).set 2 (reg x.pos)
  ((s.set 3 (reg x.left)).set 4 (reg x.right)).set 5 (reg free)

def joined (x : Site) (w v : Indices) := Sliced (down x w) v x.right (x.left+5) 4 (x.first w)
def shifted (x : Site) (w v t : Indices) := Shifted (full x v) t (x.point+1) x.point (w.map x.parent-1-x.pos)
def result (x : Site) (w u : Indices) (free : Nat) :=
  ∃ v t, joined x w v ∧ shifted x w v t ∧ u=close x w t free
def post (x : Site) (w : Indices) (free : Nat) (m : Memory) : Post := fun b ys after =>
  ∃ u, b=true ∧ ys=args x u x.right ∧ after=m ∧ result x w u free

variable {x : Site}

theorem downEdit (r : x.Room w) : Changed w (down x w) [x.left] :=
  .write r.left (by simp) (by omega) (by omega)

theorem fullEdit (r : x.Room w) (j : joined x w v) : Changed w (full x v) [x.left] := by
  have prev := downEdit r
  have store := r.left.moved prev.toSame
  have moved : Changed (down x w) v [x.left] := .move j store (by simp) (by omega) (by omega) (by split <;> omega)
  exact (prev.trans moved).trans (.write (store.moved moved.toSame) (by simp) (by omega) (by omega))

end ViveProofs.Libraries.BTree.Pages.Merge
