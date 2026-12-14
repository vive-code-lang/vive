-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Interval
import ViveProofs.Libraries.BTree.Traversal.Bank
import ViveProofs.Libraries.StructuralKeys.Reader.Relations

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Join

def code (cmp : String) : List Instr :=
  [.step (.cmp .eq (.reg 3) (.lit 0)) 16 1,
   .step (.cmp .eq (.reg 4) (.lit 0)) 16 2,
   .step (.cmp .eq (.reg 3) (.reg 4)) 13 3,
   .step (.borrow 6 0 ⟨true,[1]⟩) 4 4,
   .step (.bin .sub 7 (.reg 3) (.lit 1)) 5 5,
   .step (.borrowCell 8 6 (.reg 7)) 6 23,
   .step (.borrow 9 8 ⟨true,[0]⟩) 7 7,
   .step (.bin .sub 10 (.reg 4) (.lit 1)) 8 8,
   .step (.borrowCell 11 6 (.reg 10)) 9 24,
   .step (.borrow 12 11 ⟨true,[0]⟩) 10 10,
   .step (.set 13 (.lit 1)) 11 11,
   .step (.call cmp [] [9, 12, 13] []) 25 25,
   .step (.cmp .eq (.reg 13) (.lit 2)) 16 13,
   .step (.set 14 (.reg 3)) 14 14,
   .step (.set 15 (.reg 4)) 15 15,
   .jump 18,
   .step (.set 14 (.lit 0)) 17 17,
   .step (.set 15 (.lit 0)) 18 18,
   .step (.pack 5 [1, 2, 14, 15]) 19 19,
   .ret true,
   .step (.drop 1) 21 21,
   .step (.drop 2) 22 22,
   .ret false,
   .step (.endLoans [6]) 20 20,
   .step (.endLoans [6, 8, 9]) 20 20,
   .step (.endLoans [6, 8, 9, 11, 12]) 12 12]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  cmp : Target p
  body : Body q (code cmp.name) 10
  rank : StructuralKeys.Related .order p cmp.proc key

def inspect (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : Option (Layout p q pr) := do
  let t ← target p q 11
  return ⟨t,(← body? q (code t.name) 10).down,(← StructuralKeys.relate p t.proc .order pr).down⟩

abbrev left (v : Arena) (x : Interval) := handleAt v 0 x.lo
abbrev right (v : Arena) (x : Interval) := handleAt v 1 x.hi
def args (v : Arena) (x : Interval) (a b t : Option Value) := #[ref v.object,a,b,reg (left v x),reg (right v x),t]
abbrev input (v : Arena) (x : Interval) (s : Paths) := args v x (some s.front.value) (some s.back.value) none
abbrev output (v : Arena) (x : Interval) (s : Paths) := args v x none none (some (image v x s))

def bank (v : Arena) (x : Interval) (s : Paths) (u : Bank) :=
  ((((((u.set 0 (ref v.object)).set 1 (some s.front.value)).set 2 (some s.back.value)).set 3
      (reg (left v x))).set 4 (reg (right v x))).set 5 none)

def head_ (v : Arena) (x : Interval) (s : Paths) (u : Bank) :=
  ((bank v x s u).set 14 (reg (ticket v x false))).set 15 (reg (ticket v x true))

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (x : Interval) (s : Paths) (i : Nat) (u : Bank) :=
  At p pol q 16 i m u (Post.exact true (output v x s) m)

variable {p : Checked} {pol : RunPolicy} {m : Memory} {q : CheckedProc} {v : Arena} {x : Interval} {s : Paths}
  (w : Layout p q v.projection)
include w

private theorem pack (u : Bank) : PC p pol q m v x s 18 (head_ v x s u) := by
  let t := (((((bank v x s u).set 1 none).set 2 none).set 14 none).set 15 none).set 5 (some (image v x s))
  refine At.advance (w.body.site 18) (ok:=true) (t:=t) (after:=m) rfl ?_
  exact At.finish (w.body.site 19) (output v x s) rfl ⟨rfl,rfl,rfl⟩

theorem empty_ (empty : ¬x.live) (u : Bank) : PC p pol q m v x s 16 (bank v x s u) := by
  have z d : (0 : UInt64) = (ticket v x d).toUInt64 := by simp [ticket,Interval.pick,empty]
  refine At.compute (w.body.site 16) 14 (z false) rfl ?_
  refine At.compute (w.body.site 17) 15 (z true) rfl ?_
  exact pack w u

theorem full (valid : x.hi ≤ v.n) (nonempty : x.live) (u : Bank) : PC p pol q m v x s 13 (bank v x s u) := by
  have l : left v x = ticket v x false := held valid nonempty false
  have r : right v x = ticket v x true := held valid nonempty true
  refine At.compute (w.body.site 13) 14 (congrArg Nat.toUInt64 l) rfl ?_
  refine At.compute (w.body.site 14) 15 (congrArg Nat.toUInt64 r) rfl ?_
  exact At.jump (w.body.site 15) (pack w u)

end Join

end Range

end ViveProofs.Libraries.BTree
