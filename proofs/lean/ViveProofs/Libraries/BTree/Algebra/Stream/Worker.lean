-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Stream.Choose

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Stream

theorem loop (t : Trees) (k : Kind) (g : Layout p q t.a.projection) (i j : Nat) : resume p q pol m t k i j := by
  have f : Follow p q pol m t k i j :=
    ⟨fun l => loop t k g (i+1) j,fun r => loop t k g i (j+1),fun l r => loop t k g (i+1) (j+1)⟩
  intro a b ca cb tag s
  obtain ⟨_,r,run_,claim⟩ := Head.worker (pol:=pol) (m:=m) t g.headJob ca cb
  refine At.clear (g.body.site 0) 8 rfl ?_
  refine At.call g.head (g.body.site 1) (·.set 8 (r.word.map Value.word)) run_ rfl (restore_set rfl) ?_
  exact At.rebase (fun u => choose (s:=u) g ca cb f r claim) rfl
termination_by (t.a.n-i) + (t.b.n-j)
decreasing_by all_goals omega

theorem worker (t : Trees) (k : Kind) (g : Layout p q t.a.projection) (ca : Prepared t.a 0 a i) (cb : Prepared t.b 0 b j) :
    ∃ cost l r u v out, Returns p pol cost (Machine.frame q (args t k i j a b none)) m out.isSome (args t k l r u v out) m ∧
      result t k (pending t k i j) a b l r u v out := by
  have proof : Produces p pol (Machine.frame q (args t k i j a b none)) m (post t k (pending t k i j) a b m) := by
    refine Produces.start g.body (n:=9) (s:=bank t k i j a b Bank.empty) ?_ rfl
    exact At.rebase (loop t k g i j a b ca cb none) rfl
  obtain ⟨cost,_,_,_,ran,l,r,u,v,out,rfl,rfl,rfl,h⟩ := proof
  exact ⟨cost,l,r,u,v,out,ran,h⟩

end Stream

end Algebra

end ViveProofs.Libraries.BTree
