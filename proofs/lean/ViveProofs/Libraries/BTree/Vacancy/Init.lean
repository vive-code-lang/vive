-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Vacancy.Allocation.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Vacancy

open Resident.Stable (Indices)
open Resident.Stable.Scratch (fresh permits grant deny size_fresh retire)
open Resident.KeySort.Planning (identity)
open Traversal

namespace Init

def code (alloc : String) : List Instr :=
  [.step (.select .lt 2 (.reg 1) (.lit 4) (.lit 4) (.reg 1)) 1 1,
   .step (.call alloc [] [2, 3] []) 2 4,
   .step (.move 3 0) 3 3,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  target : Target p
  body : Body q (code target.name) 2
  create : Allocation.Layout p target.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 1
  return ⟨t,(← body? q (code t.name) 2).down,← Allocation.inspect p t.proc⟩

abbrev capacity (n : Nat) := max n 4
theorem fits (h : n < UInt64.size) : capacity n < UInt64.size := by
  have base : 4 < UInt64.size := by decide
  unfold capacity
  omega

def args (n : Nat) (v : Option Value) := #[v,reg n]

private theorem selectMax (site : q.code[pc]? = some (.step (.select .lt i a b b a) y z))
    (low : left < UInt64.size) (high : right < UInt64.size)
    (one : readArg (packed n s) a = .ok left.toUInt64) (two : readArg (packed n s) b = .ok right.toUInt64)
    (next : At p pol q n y m (Bank.set s i (reg (max left right))) P) : At p pol q n pc m s P := by
  refine At.write site i _ ?_ next
  have cmp := Library.cmp_lt low high
  by_cases smaller : left < right
  · rw [Nat.max_eq_right (by omega)]
    simp [runOp,one,two,cmp,smaller,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  · rw [Nat.max_eq_left (by omega)]
    simp [runOp,one,two,cmp,smaller,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]


theorem worker (g : Layout p q) (size : n < UInt64.size) :
    ∃ cost ok mem, Returns p pol cost (Machine.frame q (args n none)) m ok
      (args n (Allocation.value m (capacity n) ok)) mem ∧ Allocation.Receipt pol m (capacity n) ok mem := by
  let k := capacity n
  let u := Bank.empty.set 1 (reg n)
  obtain ⟨_,ok,mem,run_,state⟩ := Allocation.worker (pol:=pol) (m:=m) g.create (fits size)
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (args n none)) m ok (args n (Allocation.value m k ok)) mem := by
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=4) (s:=u) ?_ rfl
    refine selectMax (g.body.site 0) size (show 4 < UInt64.size by decide) rfl rfl ?_
    refine At.call g.target (g.body.site 1) (·.set 3 (Allocation.value m k ok)) run_ rfl
      (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
    cases ok
    · exact At.finish (g.body.site 4) (args n none) rfl ⟨rfl,rfl,rfl⟩
    · let val := Allocation.value m k true
      refine At.advance (g.body.site 2) (ok:=true) (t:=(u.set 2 (reg k)).set 0 val) (after:=mem) rfl ?_
      exact At.finish (g.body.site 3) (args n val) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,done_⟩ := proof
  exact ⟨cost,ok,mem,done_,state⟩

end Init

end Vacancy

end ViveProofs.Libraries.BTree
