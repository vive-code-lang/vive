-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Upper
import ViveProofs.Libraries.BTree.Length.Reader

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Both

def code (cmp low high size : String) : List Instr :=
  [.step (.set 8 (.lit 1)) 1 1,
   .step (.call cmp [] [1, 3, 8] []) 2 2,
   .step (.cmp .eq (.reg 8) (.lit 2)) 10 3,
   .step (.cmp .eq (.reg 8) (.lit 1)) 4 6,
   .step (.cmp .eq (.reg 2) (.lit 0)) 6 5,
   .step (.cmp .eq (.reg 4) (.lit 0)) 6 10,
   .step (.set 10 (.lit 0)) 7 7,
   .step (.call low [] [0, 1, 2, 10, 6, 7] []) 8 12,
   .step (.call high [] [0, 6, 7, 3, 4, 5] []) 9 12,
   .ret true,
   .step (.call size [] [0, 9] []) 11 12,
   .step (.cmp .eq (.reg 9) (.lit 0)) 6 12,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  cmp : Target p
  low : Target p
  high : Target p
  len : Target p
  body : Body q (code cmp.name low.name high.name len.name) 5
  rank : StructuralKeys.Related .order p cmp.proc key
  lower : Seek.Layout p low.proc key
  upper : Upper.Layout p high.proc key true
  count : Body len.proc Length.code 1

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let a ← target p q 1
  let b ← target p q 7
  let d ← target p q 8
  let e ← target p q 10
  return ⟨a,b,d,e,(← body? q (code a.name b.name d.name e.name) 5).down,
    (← StructuralKeys.relate p a.proc .order key).down,← Seek.inspect p b.proc key,← Upper.inspect p d.proc key true,
    (← body? e.proc Length.code 1).down⟩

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
  At p pol q 11 pc m s (post l h x pol m (needed v z))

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
