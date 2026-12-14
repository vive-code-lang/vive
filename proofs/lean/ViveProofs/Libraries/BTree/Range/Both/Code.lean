-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Receipts
import ViveProofs.Libraries.BTree.Length.Reader

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Both

def code (cmp seek size : String) : List Instr :=
  [.step (.set 19 (.lit 0)) 1 1,
   .step (.set 20 (.lit 1)) 2 2,
   .step (.set 6 (.lit 1)) 3 3,
   .step (.call cmp [] [1, 3, 6] []) 4 4,
   .step (.cmp .eq (.reg 6) (.lit 2)) 8 5,
   .step (.cmp .eq (.reg 6) (.lit 1)) 6 10,
   .step (.cmp .eq (.reg 2) (.lit 0)) 10 7,
   .step (.cmp .eq (.reg 4) (.lit 0)) 10 8,
   .step (.call size [] [0, 7] []) 9 9,
   .step (.cmp .eq (.reg 7) (.lit 0)) 10 33,
   .step (.call seek [] [0, 1, 2, 19, 8, 9] []) 11 33,
   .step (.call seek [] [0, 3, 4, 20, 10, 11] []) 12 32,
   .step (.cmp .eq (.reg 9) (.lit 0)) 14 13,
   .step (.cmp .eq (.reg 11) (.lit 0)) 14 17,
   .step (.set 11 (.lit 0)) 15 15,
   .step (.set 9 (.lit 0)) 16 16,
   .jump 30,
   .step (.cmp .eq (.reg 9) (.reg 11)) 30 18,
   .step (.borrow 12 0 ⟨true,[1]⟩) 19 19,
   .step (.bin .sub 13 (.reg 9) (.lit 1)) 20 20,
   .step (.borrowCell 14 12 (.reg 13)) 21 36,
   .step (.borrow 15 14 ⟨true,[0]⟩) 22 22,
   .step (.bin .sub 16 (.reg 11) (.lit 1)) 23 23,
   .step (.borrowCell 17 12 (.reg 16)) 24 37,
   .step (.borrow 18 17 ⟨true,[0]⟩) 25 25,
   .step (.set 6 (.lit 1)) 26 26,
   .step (.call cmp [] [15, 18, 6] []) 38 38,
   .step (.cmp .eq (.reg 6) (.lit 2)) 28 30,
   .step (.set 11 (.lit 0)) 29 29,
   .step (.set 9 (.lit 0)) 30 30,
   .step (.pack 5 [8, 10, 9, 11]) 31 31,
   .ret true,
   .step (.drop 8) 33 33,
   .ret false,
   .step (.drop 10) 35 35,
   .jump 32,
   .step (.endLoans [12]) 34 34,
   .step (.endLoans [12, 14, 15]) 34 34,
   .step (.endLoans [12, 14, 15, 17, 18]) 27 27]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  cmp : Target p
  seek : Target p
  len : Target p
  body : Body q (code cmp.name seek.name len.name) 15
  rank : StructuralKeys.Related .order p cmp.proc key
  bound : Seek.Layout p seek.proc key
  count : Body len.proc Length.code 1

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let cmp ← target p q 3
  let seek ← target p q 10
  let size ← target p q 8
  return ⟨cmp,seek,size,(← body? q (code cmp.name seek.name size.name) 15).down,
    (← StructuralKeys.relate p cmp.proc .order key).down,← Seek.inspect p seek.proc key,
    (← body? size.proc Length.code 1).down⟩

def args (l h : Mark v) (x : Interval) (s : Option Paths) :=
  #[ref v.object,ref l.needle,word l.strict,ref h.needle,word h.strict,result v x s]

def base (l h : Mark v) (u : Bank) :=
  (((((u.set 0 (ref v.object)).set 1 (ref l.needle)).put 2 l.strict).set 3 (ref h.needle)).put 4 h.strict).set 5 none

abbrev compatible (l h : Mark v) := Compatible (some l) (some h)

inductive Receipt (l h : Mark v) (x : Interval) (pol : RunPolicy) (m : Memory) (n : Nat) : Option Paths → Memory → Prop where
  | invalid (bad : ¬compatible l h) : Receipt l h x pol m n none m
  | accepted (yes : compatible l h) (opened : AcquiredBoth v x pol m n s mem) : Receipt l h x pol m n s mem

def post (l h : Mark v) (x : Interval) (pol : RunPolicy) (m : Memory) (n : Nat) : Post :=
  fun ok vals mem => ∃ s, ok = s.isSome ∧ vals = args l h x s ∧ Receipt l h x pol m n s mem

abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (l h : Mark v) (x : Interval) (z pc : Nat) (s : Bank) :=
  At p pol q 21 pc m s (post l h x pol m (needed v z))

theorem Receipt.success (r : Receipt l h x pol m n s mem) :
    s.isSome = true ↔ compatible l h ∧ can pol m n ∧ can pol (next_ m n) n := by
  cases r with
  | invalid no => simp [no]
  | accepted yes info => simp only [yes,true_and,info.1.success]

theorem Receipt.refusal (r : Receipt l h x pol m n none mem) : mem.held = m.held ∧
    (mem.released = m.released ∨ mem.released = m.released.push m.owners) := by
  cases r with
  | invalid => exact ⟨rfl,.inl rfl⟩
  | accepted _ h => exact h.1.refusal

end Both

end Range

end ViveProofs.Libraries.BTree
