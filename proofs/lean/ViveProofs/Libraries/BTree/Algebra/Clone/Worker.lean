-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Clone.Finish

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Clone

open Side.Clone (pos)

theorem worker (t : Trees) (g : Layout p q key) (ok : Good t c) :
    ∃ n out mem, Returns p pol n (Machine.frame q (args t c none)) m out.isSome (args t c out) mem ∧
      Result t c (empty_ c) pol m out mem := by
  let k := empty_ c
  have done : c.mode.word = 7 ↔ k = true := by
    simp only [k,empty_,decide_eq_true_eq]
    cases c.mode <;> (first | decide | rename_i e;cases e <;> decide)
  have proof : Produces p pol (Machine.frame q (args t c none)) m (post t c k pol m) := by
    refine Produces.start g.body (n:=15) (s:=init t c) ?_ rfl
    refine Records.unpack (g.body.site 0) (fields t c) rfl ?_
    obtain ⟨_,x,mid,ran,h⟩ := Side.Clone.worker (pol:=pol) (m:=m) g.inner done t.left ok.ca
    let l := pos t.a c.a k
    let r := pos t.b c.b k
    refine At.call g.target (g.body.site 1) (·.set 9 (x.map (Side.value t.a l))) ran rfl (restore_set rfl) ?_
    cases x with
    | none =>
      have result : Result t c k pol m none mid := ⟨.noFront (Range.rejected h),by simp⟩
      exact At.rebase (refused g result) rfl
    | some x =>
      obtain ⟨_,y,mem,ran',h'⟩ := Side.Clone.worker (pol:=pol) (m:=mid) g.inner done t.right ok.cb
      refine At.call g.target (g.body.site 2) (·.set 10 (y.map (Side.value t.b r))) ran' rfl (restore_set rfl) ?_
      cases y with
      | none =>
        have result : Result t c k pol m none (Resident.Stable.Scratch.retire x.path mem) :=
          ⟨.noBack (Range.issued h) (Range.rejected h'),by simp⟩
        refine Create.undo (g.body.site 12) t.a l x rfl ?_
        exact At.jump (g.body.site 13) (At.rebase (refused g result) rfl)
      | some y =>
        have result : Result t c k pol m (some (cursor t c k x y)) mem := by
          refine ⟨.complete (Range.issued h) (Range.issued h'),?_⟩
          intro d eq
          have e := Option.some.inj eq
          subst d
          exact ⟨rfl,renew ok (fun yes => of_decide_eq_true yes) h.next h'.next⟩
        exact At.rebase (done_ g result) rfl
  obtain ⟨n,_,_,mem,ran,out,rfl,rfl,h⟩ := proof
  exact ⟨n,out,mem,ran,h⟩

end Clone

end Algebra

end ViveProofs.Libraries.BTree
