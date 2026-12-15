-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Vacancy.Allocation.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Vacancy

open Traversal

namespace Init

open Collection.Construction (width)
abbrev Layout (p : Checked) (q : CheckedProc) :=
  Adapter.Implementation (Collection.Construction.Tree.init false).spec p q

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) :=
  (Collection.Construction.Tree.init false).certify? p q

abbrev capacity (n : Nat) := max n 4
theorem fits (h : n < UInt64.size) : capacity n < UInt64.size := by
  have base : 4 < UInt64.size := by decide
  unfold capacity
  omega

def args (n : Nat) (v : Option Value) := #[v,reg n]

theorem selectMax (site : q.code[pc]? = some (.step (.select .lt i a b b a) y z))
    (low : left < UInt64.size) (high : right < UInt64.size)
    (one : readArg (packed n s) a = .ok left.toUInt64) (two : readArg (packed n s) b = .ok right.toUInt64)
    (next : At p pol q n y m (Bank.set s i (reg (max left right))) P) : At p pol q n pc m s P := by
  refine At.write site i _ ?_ next
  have cmp := Library.cmp_lt low high
  by_cases smaller : left < right
  · rw [Nat.max_eq_right (by omega)]
    simp [runOp,one,two,cmp,smaller,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]
  · rw [Nat.max_eq_left (by omega)]
    simp [runOp,one,two,cmp,smaller,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

theorem worker (g : Layout p q) (size : n < UInt64.size) :
    ∃ cost ok mem, Returns p pol cost (Machine.frame q (args n none)) m ok
      (args n (Allocation.value m (capacity n) ok)) mem ∧ Allocation.Receipt pol m (capacity n) ok mem := by
  let r := Allocation.request pol m n
  have minimum : Collection.Construction.Tree.minimum r = capacity n := by
    unfold Collection.Construction.Tree.minimum Collection.Construction.capacity
    rw [show Collection.index r width=n from UInt64.toNat_ofNat_of_lt' size]
  obtain ⟨ok,after,eq,receipt⟩ := Allocation.receipt r (n:=capacity n) (by unfold capacity;omega)
  have run := g.executes r
  rw [Collection.Construction.Tree.exact,Collection.Construction.Tree.expected,minimum,eq] at run
  exact ⟨_,ok,after,run,receipt⟩

end Init

end Vacancy

end ViveProofs.Libraries.BTree
