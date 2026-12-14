-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Bound.Closest

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Bound

def code (closest : String) : List Instr :=
  [.step (.borrow 5 0 ⟨true,[0]⟩) 1 1,
   .step (.borrow 6 0 ⟨true,[1]⟩) 2 2,
   .step (.scalar 7 (.project 0 ⟨true,[3]⟩)) 3 3,
   .step (.set 8 (.lit 0)) 4 4,
   .step (.cmp .eq (.reg 7) (.lit 0)) 17 5,
   .step (.clear 9) 6 6,
   .step (.clear 10) 7 7,
   .step (.clear 11) 8 8,
   .step (.clear 12) 9 9,
   .step (.call closest [] [5, 6, 1, 7, 2, 3, 9, 10, 11, 12] []) 10 22,
   .step (.select .eq 14 (.reg 3) (.lit 0) (.lit 0) (.lit 1)) 11 11,
   .step (.bin .sub 13 (.reg 11) (.reg 14)) 12 12,
   .step (.cmp .lt (.reg 13) (.reg 9)) 13 15,
   .step (.bin .add 15 (.reg 7) (.lit 1)) 14 14,
   .step (.bin .add 8 (.reg 15) (.reg 13)) 15 15,
   .step (.set 7 (.reg 12)) 16 16,
   .jump 4,
   .step (.cmp .eq (.reg 8) (.lit 0)) 23 19,
   .ret false,
   .step (.load 16 5 (.reg 8)) 24 25,
   .step (.borrowCell 4 6 (.reg 16)) 26 27,
   .ret true,
   .step (.endLoans [5, 6]) 18 18,
   .step (.endLoans [5, 6]) 18 18,
   .step (.endLoans [5]) 20 20,
   .step (.endLoans [5, 6]) 18 18,
   .step (.endLoans [6]) 21 21,
   .step (.endLoans [6]) 18 18]

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  closest : Target p
  body : Body q (code closest.name) 12
  pick : Closest.Layout p closest.proc projection

def inspect (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : Option (Layout p q pr) := do
  let t ← target p q 9
  return ⟨t,(← body? q (code t.name) 12).down,← Closest.inspect p t.proc pr⟩

def args {v : Arena} (x : Query v) (pair : Option Value) := #[ref v.object,ref x.needle,word x.exclusive,word x.reverse,pair]

def slots {v : Arena} (x : Query v) (pair : Option Value) (s : Bank) :=
  let input := (s.set 0 (ref v.object)).set 1 (ref x.needle)
  ((input.put 2 x.exclusive).put 3 x.reverse).set 4 pair

def base {v : Arena} (x : Query v) (pair : Option Value) (s : Bank) :=
  ((slots x pair s).set 5 (ref v.table)).set 6 (ref v.entries)

def leaf (x : Query v) (saved : Nat) (s : Bank) := (base x none s).set 8 (reg saved)
def start (x : Query v) (addr saved : Nat) (s : Bank) := (leaf x saved s).set 7 (reg addr)
def node (x : Query v) (t : Node v a lo hi) (i next saved : Nat) (s : Bank) :=
  (((start x a saved s).set 9 (reg t.count)).set 12 (reg next)).set 13 (reg (Locate.candidate x.reverse i))

abbrev out {v : Arena} (x : Query v) (k : Nat) := binding v.toStore (x.answer k)
def result (x : Query v) (k : Nat) (m : Memory) : Post := fun ok vals after =>
  ok = (x.answer k).isSome ∧ vals = args x (out x k) ∧ after = m

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (k pc : Nat) (s : Bank) :=
  At p pol q 17 pc m s (result x k m)

def Route (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (k a lo hi : Nat) :=
  lo ≤ k → k ≤ hi → ∀ c, x.points lo hi c → ∀ s, PC p pol q m x k 4 (start x a c s)

def Descend (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (k : Nat) (t : Node v a l h) :=
  ∀ i, i ≤ t.count → t.inside_ i k → ∀ c, x.points (t.left i) (t.right i) c → ∀ s, PC p pol q m x k 4 (start x (Closest.below t i) c s)

end Bound

end ViveProofs.Libraries.BTree
