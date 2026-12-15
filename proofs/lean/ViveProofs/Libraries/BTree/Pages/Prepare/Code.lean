-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Prepare.Action
import ViveProofs.Libraries.BTree.Pages.Lend.Left
import ViveProofs.Libraries.BTree.Pages.Lend.Right

namespace ViveProofs.Libraries.BTree.Pages.Prepare

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def code (left right merge : String) : List Instr :=
  [.step (.bin .add 6 (.reg 1) (.lit 10)) 1 1,
   .step (.bin .add 5 (.reg 6) (.reg 2)) 2 2,
   .step (.load 7 0 (.reg 5)) 3 30,
   .step (.load 8 0 (.reg 7)) 4 30,
   .step (.cmp .lt (.lit 4) (.reg 8)) 5 7,
   .step (.set 4 (.reg 7)) 6 6,
   .ret true,
   .step (.cmp .eq (.reg 2) (.lit 0)) 21 8,
   .step (.bin .sub 10 (.reg 5) (.lit 1)) 9 9,
   .step (.load 9 0 (.reg 10)) 10 30,
   .step (.load 11 0 (.reg 9)) 11 30,
   .step (.cmp .lt (.lit 4) (.reg 11)) 12 15,
   .step (.call left [] [0, 1, 2, 7, 9] []) 13 30,
   .step (.set 4 (.reg 7)) 14 14,
   .ret true,
   .step (.load 12 0 (.reg 1)) 16 30,
   .step (.cmp .eq (.reg 2) (.reg 12)) 17 21,
   .step (.bin .sub 13 (.reg 2) (.lit 1)) 18 18,
   .step (.call merge [] [0, 1, 13, 9, 7, 3] []) 19 30,
   .step (.set 4 (.reg 9)) 20 20,
   .ret true,
   .step (.bin .add 15 (.reg 5) (.lit 1)) 22 22,
   .step (.load 14 0 (.reg 15)) 23 30,
   .step (.load 16 0 (.reg 14)) 24 30,
   .step (.cmp .lt (.lit 4) (.reg 16)) 25 27,
   .step (.call right [] [0, 1, 2, 7, 14] []) 26 30,
   .jump 28,
   .step (.call merge [] [0, 1, 2, 7, 14, 3] []) 28 30,
   .step (.set 4 (.reg 7)) 29 29,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  left : Target p
  right : Target p
  merge : Target p
  l : Lend.Layout p left.proc true
  r : Lend.Layout p right.proc false
  m : Merge.Layout p merge.proc
  body : Body q (code left.name right.name merge.name) 12

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let l ← target p q 12
  let r ← target p q 25
  let m ← target p q 18
  return ⟨l,r,m,← Lend.inspect p l.proc true,← Lend.inspect p r.proc false,← Merge.inspect p m.proc,
    (← body? q (code l.name r.name m.name) 12).down⟩

def bank (w : Indices) (a i free : Nat) (s : Bank) :=
  (((s.set 0 w.slot).set 1 (reg a)).set 2 (reg i)).set 3 (reg free)

def focus (w : Indices) (a i free addr : Nat) (s : Bank) :=
  ((bank w a i free s).set 5 (reg (a+10+i))).set 7 (reg addr)

def peer (x : Site) (w : Indices) (back : Bool) (free : Nat) (s : Bank) :=
  (focus w x.parent (Lend.pos x back) free (Lend.child x back) s).set (if back then 9 else 14)
    (reg (Lend.sibling x back))

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (pc : Nat) (patch : Bank → Bank) (P : Post) :=
  ∀ s, At p pol q 17 pc m (patch s) P

end ViveProofs.Libraries.BTree.Pages.Prepare
