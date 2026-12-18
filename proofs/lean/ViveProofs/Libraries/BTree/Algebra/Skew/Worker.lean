-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Skew.Read
import ViveProofs.Libraries.BTree.Relations.Merge.Compare

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Skew

theorem loop (t : Trees) (w : Bool) (g : Layout p q t.a.projection) (i : Nat) (a : Tape) (ok : Prepared t.a 0 a i)
    (s : Bank) : At p pol q 8 0 m (bank t w i a s) (post t w i a m) := by
  refine testZero (g.body.site 0) (left_fit t.a i) rfl ?_ ?_
  · intro empty_
    exact At.finish (g.body.site 9) (args t w i a none) rfl
      ⟨i,a,none,rfl,rfl,rfl,ok,.refl _,endSeek (spent_of empty_),rfl⟩
  intro positive
  have live := live_of positive
  obtain ⟨_,b,ran,ready,same⟩ := Side.Take.worker (m:=m) (pol:=pol) g.takeJob ok live
  obtain ⟨_,yes,test,hit⟩ := membership (m:=m) (pol:=pol) t g.hasJob live
  refine At.call g.take (g.body.site 1)
    (fun v => ((v.set 2 (Side.own t.a (i+1) b)).set 4 (reg (count_ t.a (i+1)))).set 5 (ref (t.a.key i))) ran rfl
    (Resident.restore_three rfl) ?_
  refine At.clear (g.body.site 2) 6 rfl ?_
  refine At.call g.has (g.body.site 3) (·.put 6 (number yes)) test rfl (restore_set rfl) ?_
  have move := lookup live hit w
  refine At.write (g.body.site 4) 7 (number yes) rfl ?_
  refine Relations.Merge.test (g.body.site 5) (yes==w) (by cases yes <;> cases w <;> rfl) ?_
  by_cases keep : (yes==w)
  · simp only [keep,↓reduceIte] at move ⊢
    exact At.finish (g.body.site 6) (args t w (i+1) b (some i)) rfl
      ⟨_,b,some i,rfl,rfl,rfl,ready,same,live,move,search_spend live⟩
  · simp only [Bool.eq_false_iff.mpr keep,Bool.false_eq_true,↓reduceIte] at move ⊢
    refine Resident.dropRef (g.body.site 7) (t.a.key i) rfl (At.jump (g.body.site 8) ?_)
    refine At.weaken (At.rebase (loop t w g (i+1) b ready) rfl) ?_
    rintro _ _ _ ⟨j,r,v,rfl,rfl,rfl,inside,equal_,out⟩
    exact ⟨j,r,v,rfl,rfl,rfl,inside,same.trans equal_,Effect.skip (y:=search t w (i+1)) move.omit_ (search_spend live) out⟩
termination_by t.a.n-i

theorem worker (t : Trees) (w : Bool) (g : Layout p q t.a.projection) (ok : Prepared t.a 0 a i) :
    ∃ cost j b hit, Returns p pol cost (Machine.frame q (args t w i a none)) m hit.isSome (args t w j b hit) m ∧
      result t w i a j b hit := by
  have proof : Produces p pol (Machine.frame q (args t w i a none)) m (post t w i a m) := by
    refine Produces.start g.body (n:=8) (s:=bank t w i a Bank.empty) ?_ rfl
    exact loop t w g i a ok Bank.empty
  obtain ⟨n,_,_,_,ran,j,b,hit,rfl,rfl,rfl,res⟩ := proof
  exact ⟨n,j,b,hit,ran,res⟩

end Skew

end Algebra

end ViveProofs.Libraries.BTree
