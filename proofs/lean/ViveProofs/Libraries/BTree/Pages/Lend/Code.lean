-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Transfer
import ViveProofs.Libraries.BTree.Pages.Site
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def code (slice : String) : Bool → List Instr
  | true =>
    [.step (.set 19 (.lit 4)) 1 1,
     .step (.load 5 0 (.reg 4)) 2 23,
     .step (.bin .add 6 (.reg 1) (.reg 2)) 3 3,
     .step (.bin .add 8 (.reg 3) (.lit 10)) 4 4,
     .step (.load 7 0 (.reg 8)) 5 23,
     .step (.bin .add 9 (.reg 3) (.lit 1)) 6 6,
     .step (.call slice [] [0, 3, 9, 19, 7] []) 7 23,
     .step (.bin .add 10 (.reg 3) (.lit 1)) 8 8,
     .step (.load 11 0 (.reg 6)) 9 23,
     .step (.store 0 (.reg 10) (.reg 11)) 10 23,
     .step (.bin .add 13 (.reg 4) (.reg 5)) 11 11,
     .step (.load 12 0 (.reg 13)) 12 23,
     .step (.store 0 (.reg 6) (.reg 12)) 13 23,
     .step (.cmp .eq (.reg 7) (.lit 0)) 19 14,
     .step (.bin .add 14 (.reg 3) (.lit 10)) 15 15,
     .step (.bin .add 16 (.reg 4) (.lit 10)) 16 16,
     .step (.bin .add 17 (.reg 16) (.reg 5)) 17 17,
     .step (.load 15 0 (.reg 17)) 18 23,
     .step (.store 0 (.reg 14) (.reg 15)) 19 23,
     .step (.bin .sub 18 (.reg 5) (.lit 1)) 20 20,
     .step (.store 0 (.reg 4) (.reg 18)) 21 23,
     .step (.store 0 (.reg 3) (.lit 5)) 22 23,
     .ret true,
     .ret false]
  | false =>
    [.step (.load 5 0 (.reg 4)) 1 22,
     .step (.bin .add 6 (.reg 1) (.reg 2)) 2 2,
     .step (.bin .add 7 (.reg 3) (.lit 5)) 3 3,
     .step (.bin .add 9 (.reg 6) (.lit 1)) 4 4,
     .step (.load 8 0 (.reg 9)) 5 22,
     .step (.store 0 (.reg 7) (.reg 8)) 6 22,
     .step (.bin .add 10 (.reg 6) (.lit 1)) 7 7,
     .step (.bin .add 12 (.reg 4) (.lit 1)) 8 8,
     .step (.load 11 0 (.reg 12)) 9 22,
     .step (.store 0 (.reg 10) (.reg 11)) 10 22,
     .step (.bin .add 14 (.reg 4) (.lit 10)) 11 11,
     .step (.load 13 0 (.reg 14)) 12 22,
     .step (.cmp .eq (.reg 13) (.lit 0)) 15 13,
     .step (.bin .add 15 (.reg 3) (.lit 15)) 14 14,
     .step (.store 0 (.reg 15) (.reg 13)) 15 22,
     .step (.bin .add 16 (.reg 4) (.lit 1)) 16 16,
     .step (.bin .sub 17 (.reg 5) (.lit 1)) 17 17,
     .step (.call slice [] [0, 16, 4, 17, 13] []) 18 22,
     .step (.bin .sub 18 (.reg 5) (.lit 1)) 19 19,
     .step (.store 0 (.reg 4) (.reg 18)) 20 22,
     .step (.store 0 (.reg 3) (.lit 5)) 21 22,
     .ret true,
     .ret false]

structure Layout (p : Checked) (q : CheckedProc) (back : Bool) where
  slice : Target p
  proof : Slice.Layout p slice.proc
  body : Body q (code slice.name back) (if back then 15 else 14)

def inspect (p : Checked) (q : CheckedProc) (back : Bool) : Option (Layout p q back) := do
  let t ← target p q (if back then 6 else 17)
  return ⟨t,← Slice.inspect p t.proc,(← body? q (code t.name back) (if back then 15 else 14)).down⟩

def child (x : Site) (back : Bool) := if back then x.right else x.left
def sibling (x : Site) (back : Bool) := if back then x.left else x.right
def count (x : Site) (back : Bool) (w : Indices) := w.map (sibling x back)
def pos (x : Site) (back : Bool) := if back then x.pos+1 else x.pos

def args (x : Site) (back : Bool) (w : Indices) :=
  #[w.slot,reg x.parent,reg (pos x back),reg (child x back),reg (sibling x back)]

def bank (x : Site) (back : Bool) (w : Indices) (s : Bank) :=
  let s := ((s.set 0 w.slot).set 1 (reg x.parent)).set 2 (reg (pos x back))
  (s.set 3 (reg (child x back))).set 4 (reg (sibling x back))

theorem initial (x : Site) (back : Bool) (w : Indices) (n : Nat) :
    args x back w ++ Array.replicate n none = packed (5+n) (bank x back w Bank.empty) := by
  refine Traversal.initialSlots (n:=5) _ (bank x back w Bank.empty) rfl ?_ n
  intro i low
  simp [bank,Bank.empty,Bank.set,show 0≠i by omega,show 1≠i by omega,
    show 2≠i by omega,show 3≠i by omega,show 4≠i by omega]

end ViveProofs.Libraries.BTree.Pages.Lend
