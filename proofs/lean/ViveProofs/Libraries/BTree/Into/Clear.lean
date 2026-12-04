-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Vacancy.Allocation.Worker
import ViveProofs.Libraries.BTree.Into.Drop

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Clear

open Vacancy
open Resident.KeySort.Planning (identity)

def code (empty_ into discard : String) : List Instr :=
  [.step (.set 4 (.lit 0)) 1 1,
   .step (.call empty_ [] [4, 3] []) 2 8,
   .step (.move 3 1) 3 3,
   .step (.call into [] [0, 2] []) 4 7,
   .step (.move 1 0) 5 5,
   .step (.call discard [] [2] []) 6 8,
   .ret true,
   .step (.drop 1) 8 8,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  fresh : Target p
  consume : Target p
  end_ : Target p
  body : Body q (code fresh.name consume.name end_.name) 4
  new_ : Allocation.Layout p fresh.proc
  open_ : Body consume.proc Open.code 12
  drop_ : Drop.Layout p end_.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 1
  let j ← target p q 3
  let e ← target p q 5
  return ⟨t,j,e,(← body? q (code t.name j.name e.name) 4).down,← Allocation.inspect p t.proc,
    (← body? j.proc Open.code 12).down,← Drop.inspect p e.proc⟩

def finish (v : Arena) (m : Memory) := Drop.finish v (whole v) (identity (identity m))

theorem worker (g : Layout p q) (fit : Fits v z) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[some v.object]) m true #[some (Allocation.image m 0)] (finish v m) := by
  let mem := identity (identity m)
  let empty_ := some (Allocation.image m 0)
  let iter := some (value v (begin_ v) (whole v))
  obtain ⟨_,ctor⟩ := Allocation.empty (m:=m) (pol:=pol) g.new_
  obtain ⟨_,into⟩ := Open.worker (p:=p) (m:=mem) (pol:=pol) g.open_ v fit.path
  obtain ⟨_,done⟩ := Drop.worker (m:=mem) (pol:=pol) g.drop_ fit Consuming.init
  let s := Bank.empty.set 0 (some v.object)
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=5) (s:=s) ?_ rfl
  refine At.write (g.body.site 0) 4 0 rfl ?_
  refine At.call g.fresh (g.body.site 1) (·.set 3 empty_) ctor rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine At.advance (g.body.site 2) (ok:=true) (t:=(s.set 1 empty_).put 4 0) (after:=mem) rfl ?_
  refine At.call g.consume (g.body.site 3) (fun b => (b.set 0 none).set 2 iter) into rfl
    (by exact Nat.le_refl 2) (restore_pair (by simp) (by simp) rfl) ?_
  refine At.advance (g.body.site 4) (ok:=true) (t:=((s.set 0 empty_).put 4 0).set 2 iter) (after:=mem) rfl ?_
  refine At.call g.end_ (g.body.site 5) (·.set 2 none) done rfl (by exact Nat.le_refl 1) (restore_set (by simp) rfl) ?_
  exact At.finish (g.body.site 6) #[empty_] rfl ⟨rfl,rfl,rfl⟩

end Clear

end Into

end ViveProofs.Libraries.BTree
