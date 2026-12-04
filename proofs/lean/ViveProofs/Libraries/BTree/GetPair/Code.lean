-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Probe
import ViveProofs.Libraries.BTree.Model.Lookup

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace GetPair

open Resident (dropRef)

def code (probe : String) : List Instr :=
  [.step (.borrow 3 0 ⟨true,[0]⟩) 1 1,
   .step (.borrow 4 0 ⟨true,[1]⟩) 2 2,
   .step (.borrow 5 0 ⟨true,[3]⟩) 3 3,
   .step (.scalar 6 (.project 5 ⟨true,[]⟩)) 4 4,
   .step (.drop 5) 5 5,
   .step (.set 8 (.lit 0)) 6 6,
   .step (.load 7 3 (.reg 6)) 7 35,
   .step (.set 9 (.lit 0)) 8 8,
   .step (.cmp .eq (.reg 7) (.lit 0)) 26 9,
   .step (.bin .add 10 (.reg 6) (.reg 7)) 10 10,
   .step (.call probe [] [3, 4, 1, 10, 2, 8] []) 11 35,
   .step (.cmp .eq (.reg 8) (.lit 1)) 32 12,
   .step (.drop 2) 13 13,
   .step (.cmp .eq (.reg 8) (.lit 0)) 14 16,
   .step (.set 9 (.reg 7)) 15 15,
   .jump 26,
   .step (.bin .sub 11 (.reg 7) (.lit 1)) 17 17,
   .step (.bin .add 12 (.reg 6) (.lit 1)) 18 18,
   .step (.cmp .lt (.reg 9) (.reg 11)) 19 26,
   .step (.bin .add 10 (.reg 12) (.reg 9)) 20 20,
   .step (.call probe [] [3, 4, 1, 10, 2, 8] []) 21 35,
   .step (.cmp .eq (.reg 8) (.lit 1)) 32 22,
   .step (.drop 2) 23 23,
   .step (.cmp .eq (.reg 8) (.lit 0)) 24 26,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 25 25,
   .jump 18,
   .step (.bin .add 10 (.reg 6) (.lit 10)) 27 27,
   .step (.load 6 3 (.reg 10)) 28 35,
   .step (.cmp .eq (.reg 6) (.lit 0)) 35 29,
   .step (.bin .add 10 (.reg 10) (.reg 9)) 30 30,
   .step (.load 6 3 (.reg 10)) 31 35,
   .step (.cmp .eq (.reg 6) (.lit 0)) 35 6,
   .step (.drop 4) 33 33,
   .step (.drop 3) 34 34,
   .ret true,
   .step (.drop 4) 36 36,
   .step (.drop 3) 37 37,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  probe : Target p
  body : Body q (code probe.name) 10
  pick : Probe.Layout p probe.proc projection

def inspect (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : Option (Layout p q pr) := do
  let t ← target p q 10
  return ⟨t,(← body? q (code t.name) 10).down,← Probe.inspect p t.proc pr⟩


def args (v : Arena) (needle : Value) (pair : Option Value) := #[ref v.object,ref needle,pair]

def slots {v : Arena} (x : Lookup v) (pair : Option Value) (s : Bank) :=
  ((s.set 0 (ref v.object)).set 1 (ref x.needle)).set 2 pair

def base {v : Arena} (x : Lookup v) (pair : Option Value) (s : Bank) :=
  ((slots x pair s).set 3 (ref v.table)).set 4 (ref v.entries)

def start (x : Lookup v) (addr : Nat) (s : Bank) := (base x none s).set 6 (reg addr)
def node (x : Lookup v) (h : Node v a l u) (i : Nat) (s : Bank) :=
  ((start x a s).set 7 (reg h.count)).set 9 (reg i)
def scan (x : Lookup v) (t : Node v a l u) (i : Nat) (s : Bank) :=
  ((node x t i s).set 11 (reg (t.count-1))).set 12 (reg (a+1))
def hit (s : Bank) (v : Arena) (i : Nat) (tag : UInt64) := (s.set 2 (ref (v.pair i))).put 8 tag

def result {v : Arena} (x : Lookup v) (m : Memory) : Post := fun ok vals after =>
  ok = x.rank.isSome ∧ vals = args v x.needle (binding v.toStore x.rank) ∧ after = m

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Lookup v) (pc : Nat) (s : Bank) :=
  At p pol q 13 pc m s (result x m)

def Route (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Lookup v) (a lo hi : Nat) :=
  x.between lo hi → ∀ s, PC p pol q m x 6 (start x a s)

def Descend (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Lookup v) (t : Node v a l h) :=
  ∀ i, i ≤ t.count → x.below t i → ∀ s, PC p pol q m x 26 (node x t i s)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {v : Arena} {x : Lookup v}
  {a l h i : Nat} (g : Layout p q v.projection) {t : Node v a l h}

include g

theorem found (chosen : x.rank = some i) (s : Bank) : PC p pol q m x 32 (base x (ref (v.pair i)) s) := by
  refine dropRef (g.body.site 32) v.entries rfl ?_
  refine dropRef (g.body.site 33) v.table rfl ?_
  refine At.finish (g.body.site 34) (args v x.needle (ref (v.pair i))) rfl ?_
  simp [result,chosen,binding,ref]

theorem missing (chosen : x.rank = none) (s : Bank) : PC p pol q m x 35 (base x none s) := by
  refine dropRef (g.body.site 35) v.entries rfl ?_
  refine dropRef (g.body.site 36) v.table rfl ?_
  refine At.finish (g.body.site 37) (args v x.needle none) rfl ?_
  simp [result,chosen,binding]

theorem leaf (t : Node v a l h) (marker : t.child 0 = 0)
    (stop : ∀ i, i ≤ t.count → t.left i = t.right i) : Descend p pol q m x t := by
  intro i low match_ s
  have no := match_.empty (stop i low)
  refine At.compute (g.body.site 26) 10 (add a 10) rfl ?_
  refine v.load (g.body.site 27) (t.links (i:=0) (Nat.zero_le _)) marker rfl rfl ?_
  refine At.zero (g.body.site 28) 0 rfl (fun _ => ?_) (by simp)
  exact At.rebase (missing g no) rfl

theorem follow (t : Node v a l h) (active : ∀ i, i ≤ t.count → t.child i ≠ 0)
    (next : ∀ i, i ≤ t.count → Route p pol q m x (t.child i) (t.left i) (t.right i)) :
    Descend p pol q m x t := by
  intro i low match_ s
  have first := Nat.zero_le t.count
  have fits (j : Nat) : t.child j < UInt64.size := v.nodes.sized _
  refine At.compute (g.body.site 26) 10 (add a 10) rfl ?_
  refine v.load (g.body.site 27) (t.links first) (show v.cell (a+10) = t.child 0 from rfl) rfl rfl ?_
  refine testZero (g.body.site 28) (fits 0) rfl (fun h => (active 0 first h).elim) (fun _ => ?_)
  refine At.compute (g.body.site 29) 10 (add (a+10) i) rfl ?_
  refine v.load (g.body.site 30) (t.links low) (show v.cell _ = t.child i from rfl) rfl rfl ?_
  refine testZero (g.body.site 31) (fits i) rfl (fun h => (active i low h).elim) (fun _ => ?_)
  exact At.rebase (next _ low match_) rfl

end GetPair

end ViveProofs.Libraries.BTree
