-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Edge.Map

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Edge

open Resident (dropRef)

namespace Set

def code (choose : String) (last : Bool) : List Instr :=
  [.step (.borrow 2 0 ⟨true,[0]⟩) 1 1,
   .step (.set 3 (.lit (flag last))) 2 2,
   .step (.call choose [] [2,3,1] []) 5 7,
   .ret true,.ret false,
   .step (.endLoans [2]) 6 6,.jump 3,
   .step (.endLoans [2]) 8 8,.jump 4]

structure Layout (p : Checked) (q : CheckedProc) (last : Bool) where
  target_ : Target p
  body : Body q (code target_.name last) 2
  inner : SelectKey.Layout p target_.proc

def inspect (p : Checked) (q : CheckedProc) (last : Bool) : Option (Layout p q last) := do
  let t ← target p q 2
  return ⟨t,(← body? q (code t.name last) 2).down,← SelectKey.inspect p t.proc⟩

def args (v : Arena) (out : Option Value) := #[ref v.set,out]

theorem worker (g : Layout p q last) (v : Arena) (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v none)) m (rank v last).isSome (args v (key v last)) m := by
  obtain ⟨_,choose⟩ := SelectKey.worker (m:=m) (pol:=pol) g.inner v last valid
  apply StructuralKeys.Owned.returns
  let s := Bank.empty.set 0 (ref v.set)
  refine Produces.start g.body (n:=4) (s:=s) ?_ rfl
  refine At.borrow (g.body.site 0) v.object rfl ?_
  refine At.write (g.body.site 1) 3 (flag last) rfl ?_
  refine At.call g.target_ (g.body.site 2) (·.set 1 (key v last)) choose rfl (by exact Nat.le_refl 3)
    (restore_set (by simp) rfl) ?_
  let done := (s.put 3 (flag last)).set 1 (key v last)
  cases (rank v last).isSome with
  | true =>
    refine At.advance (g.body.site 5) (ok:=true) (t:=done) (after:=m) rfl (At.jump (g.body.site 6) ?_)
    exact At.finish (g.body.site 3) (args v (key v last)) rfl ⟨rfl,rfl,rfl⟩
  | false =>
    refine At.advance (g.body.site 7) (ok:=true) (t:=done) (after:=m) rfl (At.jump (g.body.site 8) ?_)
    exact At.finish (g.body.site 4) (args v (key v last)) rfl ⟨rfl,rfl,rfl⟩

end Set

end Edge

end ViveProofs.Libraries.BTree
