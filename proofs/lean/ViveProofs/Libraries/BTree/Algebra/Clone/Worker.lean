-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Clone.Finish

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Clone

private theorem join (g : Layout p q key) (k : Bool) (continue_ : At p pol q 15 8 m s P) :
    At p pol q 15 (if k then 5 else 8) m s P := by
  cases k
  · exact continue_
  · exact At.jump (g.body.site 5) continue_

theorem copies (t : Trees) (g : Layout p q key) (k : Bool) (ok : Good t c) (cond : k = true → c.mode = .done) :
    At p pol q 15 (if k then 3 else 6) m (input t c k) (post t c k pol m) := by
  have one : q.code[if k then 3 else 6]? =
      some (.step (.call (reader g k).name [] [0,if k then 11 else 4,5] []) (if k then 4 else 7) 15) := by
    cases k
    · exact g.body.site 6
    · exact g.body.site 3
  have two : q.code[if k then 4 else 7]? =
      some (.step (.call (reader g k).name [] [1,if k then 11 else 6,7] []) (if k then 5 else 8) 14) := by
    cases k
    · exact g.body.site 7
    · exact g.body.site 4
  obtain ⟨_,x,mid,ran,h⟩ := side (pol:=pol) (m:=m) g t.a c.a k t.left ok.ca
  let l := pos t.a c.a k
  let r := pos t.b c.b k
  refine At.call (reader g k) one (·.set 5 (x.map (Side.value t.a l))) ran
    (by cases k <;> rfl) (by exact Nat.le_refl 3) (restore_set (by simp) (by cases k <;> rfl)) ?_
  cases x with
  | none =>
    have result : Result t c k pol m none mid := ⟨.noFront (Range.rejected h),by simp⟩
    exact At.rebase (refused g result) (by cases k <;> rfl)
  | some x =>
    obtain ⟨_,y,mem,ran',h'⟩ := side (pol:=pol) (m:=mid) g t.b c.b k t.right ok.cb
    refine At.call (reader g k) two (·.set 7 (y.map (Side.value t.b r))) ran'
      (by cases k <;> rfl) (by exact Nat.le_refl 3) (restore_set (by simp) (by cases k <;> rfl)) ?_
    cases y with
    | none =>
      have result : Result t c k pol m none (Resident.Stable.Scratch.retire x.path mem) :=
        ⟨.noBack (Range.issued h) (Range.rejected h'),by simp⟩
      refine Create.undo (g.body.site 14) t.a l x (by cases k <;> rfl) ?_
      exact At.rebase (refused g result) (by cases k <;> rfl)
    | some y =>
      have result : Result t c k pol m (some (cursor t c k x y)) mem := by
        refine ⟨.complete (Range.issued h) (Range.issued h'),?_⟩
        intro d eq
        have e := Option.some.inj eq
        subst d
        exact ⟨rfl,renew ok cond h.next h'.next⟩
      refine join g k ?_
      exact At.rebase (done_ g result) (by cases k <;> rfl)

theorem worker (t : Trees) (g : Layout p q key) (ok : Good t c) :
    ∃ n out mem, Returns p pol n (Machine.frame q (args t c none)) m out.isSome (args t c out) mem ∧
      Result t c (empty_ c) pol m out mem := by
  have is_ : c.mode.word = 7 ↔ c.mode = .done := by
    cases c.mode <;> (first | decide | rename_i e;cases e <;> decide)
  have proof : Produces p pol (Machine.frame q (args t c none)) m (post t c (empty_ c) pol m) := by
    refine Produces.start g.body (n:=15) (s:=init t c) ?_ rfl
    refine Records.unpack (g.body.site 0) (fields t c) rfl ?_
    refine At.eq (g.body.site 1) c.mode.word rfl ?_ ?_
    · intro yes
      have same := is_.mp yes
      simp only [empty_,same,decide_true]
      refine At.write (g.body.site 2) 11 0 rfl ?_
      exact copies t g true ok (fun _ => same)
    · intro no
      have ne : c.mode ≠ .done := fun eq => no (is_.mpr eq)
      simp only [empty_,ne,decide_false]
      exact copies t g false ok (by simp)
  obtain ⟨n,_,_,mem,ran,out,rfl,rfl,h⟩ := proof
  exact ⟨n,out,mem,ran,h⟩

end Clone

end Algebra

end ViveProofs.Libraries.BTree
