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
   .step (.cmp .eq (.reg 7) (.lit 0)) 26 5,
   .step (.load 9 5 (.reg 7)) 6 31,
   .step (.clear 13) 7 7,
   .step (.clear 14) 8 8,
   .step (.clear 15) 9 9,
   .step (.call closest [] [5, 6, 1, 7, 9, 2, 3, 13, 14, 15] []) 10 32,
   .step (.set 10 (.reg 13)) 11 11,
   .step (.set 11 (.reg 14)) 12 12,
   .step (.move 15 12) 13 13,
   .step (.cmp .lt (.reg 14) (.reg 9)) 14 16,
   .step (.bin .add 16 (.reg 7) (.lit 1)) 15 15,
   .step (.bin .add 8 (.reg 16) (.reg 14)) 16 16,
   .step (.scalar 17 (.wordOfBool 12)) 17 17,
   .step (.cmp .eq (.reg 17) (.lit 0)) 19 18,
   .jump 26,
   .step (.bin .add 18 (.reg 7) (.lit 10)) 20 20,
   .step (.load 19 5 (.reg 18)) 21 33,
   .step (.cmp .eq (.reg 19) (.lit 0)) 22 23,
   .jump 26,
   .step (.bin .add 20 (.reg 18) (.reg 13)) 24 24,
   .step (.load 7 5 (.reg 20)) 25 34,
   .jump 4,
   .step (.cmp .eq (.reg 8) (.lit 0)) 35 28,
   .ret false,
   .step (.load 21 5 (.reg 8)) 36 37,
   .step (.borrowCell 4 6 (.reg 21)) 38 39,
   .ret true,
   .step (.endLoans [5, 6]) 27 27,
   .step (.endLoans [5, 6]) 27 27,
   .step (.endLoans [5, 6]) 27 27,
   .step (.endLoans [5, 6]) 27 27,
   .step (.endLoans [5, 6]) 27 27,
   .step (.endLoans [5]) 29 29,
   .step (.endLoans [5, 6]) 27 27,
   .step (.endLoans [6]) 30 30,
   .step (.endLoans [6]) 27 27]

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  closest : Target p
  body : Body q (code closest.name) 17
  pick : Closest.Layout p closest.proc projection

def inspect (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : Option (Layout p q pr) := do
  let t ← target p q 9
  return ⟨t,(← body? q (code t.name) 17).down,← Closest.inspect p t.proc pr⟩

def args {v : Arena} (x : Query v) (pair : Option Value) := #[ref v.object,ref x.needle,word x.exclusive,word x.reverse,pair]

def slots {v : Arena} (x : Query v) (pair : Option Value) (s : Bank) :=
  let input := (s.set 0 (ref v.object)).set 1 (ref x.needle)
  ((input.put 2 x.exclusive).put 3 x.reverse).set 4 pair

def base {v : Arena} (x : Query v) (pair : Option Value) (s : Bank) :=
  ((slots x pair s).set 5 (ref v.table)).set 6 (ref v.entries)

def leaf (x : Query v) (saved : Nat) (s : Bank) := (base x none s).set 8 (reg saved)
def start (x : Query v) (addr saved : Nat) (s : Bank) := (leaf x saved s).set 7 (reg addr)
def node (x : Query v) (t : Node v a lo hi) (i saved : Nat) (s : Bank) :=
  ((start x a saved s).set 9 (reg t.count)).set 13 (reg i)

abbrev out {v : Arena} (x : Query v) (k : Nat) := binding v.toStore (x.answer k)
def result (x : Query v) (k : Nat) (m : Memory) : Post := fun ok vals after =>
  ok = (x.answer k).isSome ∧ vals = args x (out x k) ∧ after = m

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (k pc : Nat) (s : Bank) :=
  At p pol q 22 pc m s (result x k m)

def Route (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (k a lo hi : Nat) :=
  lo ≤ k → k ≤ hi → ∀ c, x.points lo hi c → ∀ s, PC p pol q m x k 4 (start x a c s)

def Descend (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (k : Nat) (t : Node v a l h) :=
  ∀ i, i ≤ t.count → t.inside_ i k → ∀ c, x.points (t.left i) (t.right i) c → ∀ s, PC p pol q m x k 19 (node x t i c s)

end Bound

end ViveProofs.Libraries.BTree
