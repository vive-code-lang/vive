-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Probe
import ViveProofs.Libraries.BTree.Model.Position

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Bound

open Resident (dropRef)

def code (probe : String) : List Instr :=
  [.step (.borrow 5 0 ⟨true,[0]⟩) 1 1,
   .step (.borrow 6 0 ⟨true,[1]⟩) 2 2,
   .step (.borrow 7 0 ⟨true,[3]⟩) 3 3,
   .step (.scalar 8 (.project 7 ⟨true,[]⟩)) 4 4,
   .step (.drop 7) 5 5,
   .step (.set 11 (.lit 0)) 6 6,
   .step (.set 12 (.lit 0)) 7 7,
   .step (.load 9 5 (.reg 8)) 8 41,
   .step (.bin .add 13 (.reg 8) (.lit 1)) 9 9,
   .step (.set 14 (.lit 0)) 10 10,
   .step (.cmp .lt (.reg 14) (.reg 9)) 11 23,
   .step (.bin .add 15 (.reg 13) (.reg 14)) 12 12,
   .step (.call probe [] [5, 6, 1, 15, 4, 12] []) 13 41,
   .step (.cmp .eq (.reg 12) (.lit 1)) 14 19,
   .step (.cmp .eq (.reg 2) (.lit 0)) 38 15,
   .step (.drop 4) 16 16,
   .step (.cmp .eq (.reg 3) (.lit 0)) 17 23,
   .step (.bin .add 14 (.reg 14) (.lit 1)) 18 18,
   .jump 23,
   .step (.drop 4) 20 20,
   .step (.cmp .eq (.reg 12) (.lit 0)) 21 23,
   .step (.bin .add 14 (.reg 14) (.lit 1)) 22 22,
   .jump 10,
   .step (.cmp .eq (.reg 3) (.lit 0)) 24 27,
   .step (.cmp .lt (.reg 14) (.reg 9)) 25 29,
   .step (.bin .add 11 (.reg 13) (.reg 14)) 26 26,
   .jump 29,
   .step (.cmp .eq (.reg 14) (.lit 0)) 29 28,
   .step (.bin .add 11 (.reg 8) (.reg 14)) 29 29,
   .step (.bin .add 15 (.reg 8) (.lit 10)) 30 30,
   .step (.load 8 5 (.reg 15)) 31 41,
   .step (.cmp .eq (.reg 8) (.lit 0)) 35 32,
   .step (.bin .add 15 (.reg 15) (.reg 14)) 33 33,
   .step (.load 8 5 (.reg 15)) 34 41,
   .step (.cmp .eq (.reg 8) (.lit 0)) 35 7,
   .step (.cmp .eq (.reg 11) (.lit 0)) 41 36,
   .step (.load 10 5 (.reg 11)) 37 41,
   .step (.borrowCell 4 6 (.reg 10)) 38 41,
   .step (.drop 6) 39 39,
   .step (.drop 5) 40 40,
   .ret true,
   .step (.drop 6) 42 42,
   .step (.drop 5) 43 43,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  probe : Target p
  body : Body q (code probe.name) 11
  pick : Probe.Layout p probe.proc projection

def inspect (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : Option (Layout p q pr) := do
  let t ← target p q 12
  return ⟨t,(← body? q (code t.name) 11).down,← Probe.inspect p t.proc pr⟩

def args {v : Arena} (x : Query v) (pair : Option Value) := #[ref v.object,ref x.needle,word x.exclusive,word x.reverse,pair]

def slots {v : Arena} (x : Query v) (pair : Option Value) (s : Bank) :=
  let input := (s.set 0 (ref v.object)).set 1 (ref x.needle)
  ((input.put 2 x.exclusive).put 3 x.reverse).set 4 pair

def base {v : Arena} (x : Query v) (pair : Option Value) (s : Bank) :=
  ((slots x pair s).set 5 (ref v.table)).set 6 (ref v.entries)

def leaf (x : Query v) (saved : Nat) (s : Bank) := (base x none s).set 11 (reg saved)
def start (x : Query v) (addr saved : Nat) (s : Bank) := (leaf x saved s).set 8 (reg addr)
def state (x : Query v) (addr count i saved : Nat) (s : Bank) :=
  (((start x addr saved s).set 9 (reg count)).set 13 (reg (addr+1))).set 14 (reg i)
def node (x : Query v) (h : Node v a lo hi) (i saved : Nat) (s : Bank) := state x a h.count i saved s

abbrev out {v : Arena} (x : Query v) (k : Nat) := binding v.toStore (x.answer k)
def result (x : Query v) (k : Nat) (m : Memory) : Post := fun ok vals after =>
  ok = (x.answer k).isSome ∧ vals = args x (out x k) ∧ after = m

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (k pc : Nat) (s : Bank) :=
  At p pol q 16 pc m s (result x k m)

def Route (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (k a lo hi : Nat) :=
  lo ≤ k → k ≤ hi → ∀ c, x.points lo hi c → ∀ s, PC p pol q m x k 7 (start x a c s)

def Descend (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Query v) (k : Nat) (t : Node v a l h) :=
  ∀ i, i ≤ t.count → t.inside_ i k → ∀ c, x.points (t.left i) (t.right i) c → ∀ s, PC p pol q m x k 29 (node x t i c s)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {v : Arena} {x : Query v} {k a l h c i : Nat} (g : Layout p q v.projection)

include g

theorem found (chosen : x.answer k = some i) (s : Bank) : PC p pol q m x k 38 (base x (ref (v.pair i)) s) := by
  refine dropRef (g.body.site 38) v.entries rfl ?_
  refine dropRef (g.body.site 39) v.table rfl ?_
  refine At.finish (g.body.site 40) (args x (ref (v.pair i))) rfl ?_
  simp [result,out,chosen,binding,ref]

theorem missing (chosen : x.answer k = none) (s : Bank) : PC p pol q m x k 41 (base x none s) := by
  refine dropRef (g.body.site 41) v.entries rfl ?_
  refine dropRef (g.body.site 42) v.table rfl ?_
  refine At.finish (g.body.site 43) (args x none) rfl ?_
  simp [result,out,chosen,binding]

end Bound

end ViveProofs.Libraries.BTree
