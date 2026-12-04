-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Interval
import ViveProofs.Libraries.BTree.Traversal.Bank
import ViveProofs.Libraries.BTree.Probe

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Join

def code (cmp : String) : List Instr :=
  [.step (.cmp .eq (.reg 3) (.lit 0)) 19 1,
   .step (.cmp .eq (.reg 4) (.lit 0)) 19 2,
   .step (.cmp .eq (.reg 3) (.reg 4)) 16 3,
   .step (.borrow 11 0 ⟨true,[1]⟩) 4 4,
   .step (.bin .sub 12 (.reg 3) (.lit 1)) 5 5,
   .step (.borrowCell 6 11 (.reg 12)) 6 28,
   .step (.bin .sub 12 (.reg 4) (.lit 1)) 7 7,
   .step (.borrowCell 7 11 (.reg 12)) 8 23,
   .step (.borrow 8 6 ⟨true,[0]⟩) 9 9,
   .step (.borrow 9 7 ⟨true,[0]⟩) 10 10,
   .step (.set 10 (.lit 1)) 11 11,
   .step (.call cmp [] [8, 9, 10] []) 30 30,
   .step (.drop 7) 13 13,
   .step (.drop 6) 14 14,
   .jump 32,
   .step (.cmp .eq (.reg 10) (.lit 2)) 19 16,
   .step (.set 13 (.reg 3)) 17 17,
   .step (.set 14 (.reg 4)) 18 18,
   .jump 21,
   .step (.set 13 (.lit 0)) 20 20,
   .step (.set 14 (.lit 0)) 21 21,
   .step (.pack 5 [1, 2, 13, 14]) 22 22,
   .ret true,
   .step (.drop 6) 24 24,
   .jump 34,
   .step (.drop 1) 26 26,
   .step (.drop 2) 27 27,
   .ret false,
   .step (.endLoans [11]) 29 29,
   .jump 25,
   .step (.endLoans [8, 9]) 31 31,
   .jump 12,
   .step (.endLoans [11]) 33 33,
   .jump 15,
   .step (.endLoans [11]) 35 35,
   .jump 25]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  cmp : Target p
  body : Body q (code cmp.name) 9
  rank : StructuralKeys.Related .order p cmp.proc key

def inspect (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : Option (Layout p q pr) := do
  let t ← target p q 11
  return ⟨t,(← body? q (code t.name) 9).down,(← StructuralKeys.relate p t.proc .order pr).down⟩

abbrev left (v : Arena) (x : Interval) := handleAt v 0 x.lo
abbrev right (v : Arena) (x : Interval) := handleAt v 1 x.hi
def args (v : Arena) (x : Interval) (a b t : Option Value) := #[ref v.object,a,b,reg (left v x),reg (right v x),t]
abbrev input (v : Arena) (x : Interval) (s : Paths) := args v x (some s.front.value) (some s.back.value) none
abbrev output (v : Arena) (x : Interval) (s : Paths) := args v x none none (some (image v x s))

def bank (v : Arena) (x : Interval) (s : Paths) (u : Bank) :=
  ((((((u.set 0 (ref v.object)).set 1 (some s.front.value)).set 2 (some s.back.value)).set 3
      (reg (left v x))).set 4 (reg (right v x))).set 5 none)

def head_ (v : Arena) (x : Interval) (s : Paths) (u : Bank) :=
  ((bank v x s u).set 13 (reg (ticket v x false))).set 14 (reg (ticket v x true))

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (x : Interval) (s : Paths) (i : Nat) (u : Bank) :=
  At p pol q 15 i m u (StructuralKeys.Owned.output true (output v x s) m)

variable {p : Checked} {pol : RunPolicy} {m : Memory} {q : CheckedProc} {v : Arena} {x : Interval} {s : Paths}
  (w : Layout p q v.projection)
include w

private theorem pack (u : Bank) : PC p pol q m v x s 21 (head_ v x s u) := by
  let t := (((((bank v x s u).set 1 none).set 2 none).set 13 none).set 14 none).set 5 (some (image v x s))
  refine At.advance (w.body.site 21) (ok:=true) (t:=t) (after:=m) rfl ?_
  exact At.finish (w.body.site 22) (output v x s) rfl ⟨rfl,rfl,rfl⟩

theorem empty_ (empty : ¬x.live) (u : Bank) : PC p pol q m v x s 19 (bank v x s u) := by
  have z d : (0 : UInt64) = (ticket v x d).toUInt64 := by simp [ticket,Interval.pick,empty]
  refine At.compute (w.body.site 19) 13 (z false) rfl ?_
  refine At.compute (w.body.site 20) 14 (z true) rfl ?_
  exact pack w u

theorem full (valid : x.hi ≤ v.n) (nonempty : x.live) (u : Bank) : PC p pol q m v x s 16 (bank v x s u) := by
  have l : left v x = ticket v x false := held valid nonempty false
  have r : right v x = ticket v x true := held valid nonempty true
  refine At.compute (w.body.site 16) 13 (congrArg Nat.toUInt64 l) rfl ?_
  refine At.compute (w.body.site 17) 14 (congrArg Nat.toUInt64 r) rfl ?_
  exact At.jump (w.body.site 18) (pack w u)

end Join

end Range

end ViveProofs.Libraries.BTree
