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
  obtain ⟨_,r,run_,claim⟩ := Head.worker (pol:=pol) (m:=m) t g.headJob ca cb tag
  refine At.call g.head (g.body.site 1) (·.put 8 (r.word tag)) run_ rfl (by exact Nat.le_refl 5) (restore_set (by simp) rfl) ?_
  exact At.rebase (fun u => choose (s:=u) (h:=tag) g ca cb f r claim) rfl
termination_by (t.a.n-i) + (t.b.n-j)
decreasing_by all_goals omega

theorem worker (t : Trees) (k : Kind) (g : Layout p q t.a.projection) (ca : Prepared t.a 0 a i) (cb : Prepared t.b 0 b j) :
    ∃ cost l r u v out, Returns p pol cost (Machine.frame q (args t k i j a b none)) m out.isSome (args t k l r u v out) m ∧
      result t k (pending t k i j) a b l r u v out := by
  have proof : Produces p pol (Machine.frame q (args t k i j a b none)) m (post t k (pending t k i j) a b m) := by
    refine Produces.start g.body (n:=9) (s:=bank t k i j a b Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 8 0 rfl ?_
    exact loop t k g i j a b ca cb 0 Bank.empty
  obtain ⟨cost,_,_,_,ran,l,r,u,v,out,rfl,rfl,rfl,h⟩ := proof
  exact ⟨cost,l,r,u,v,out,ran,h⟩

end Stream

end Algebra

end ViveProofs.Libraries.BTree
