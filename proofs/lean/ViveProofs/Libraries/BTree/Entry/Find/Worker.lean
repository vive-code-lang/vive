-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Find.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Find

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {x : Needle v} {a l h : Nat} {t : Node v a l h} (g : Layout p q v.projection)
include g

omit g in
private theorem addr {v : Arena} (t : Tree v a l h z) : a < UInt64.size := by
  cases t with
  | leaf node _ _ | branch node _ _ _ => exact Nat.lt_trans node.base v.words

theorem descend (tree : Tree v a l h z) : route p q pol m x a l h := by
  induction tree with
  | leaf t marker closed =>
    refine node g t ?_
    intro i count range u
    obtain ⟨none_,pos⟩ := range.empty (closed i count)
    have no : Selected x _ i none := .absent none_ (.leaf t marker count ⟨pos.symm,(closed i count).symm.trans pos.symm⟩)
    refine At.bin (g.body.site 8) (add _ 10) rfl ?_
    refine v.load (g.body.site 9) (t.links (i:=0) (Nat.zero_le _)) marker rfl rfl ?_
    refine At.zero (g.body.site 10) 0 rfl (fun _=>?_) (fun bad=>(bad rfl).elim)
    exact At.finish (g.body.site 11) (args x _ i none) rfl ⟨_,i,none,rfl,rfl,rfl,no⟩
  | branch t _ _ kids ih =>
    refine node g t ?_
    intro i count range u
    have c := kids 0 (Nat.zero_le _)
    refine At.bin (g.body.site 8) (add _ 10) rfl ?_
    refine v.load (g.body.site 9) (t.links (i:=0) (Nat.zero_le _)) (show _ = t.child 0 from rfl) rfl rfl ?_
    refine testZero (g.body.site 10) (addr c) rfl (fun bad=>(c.nonzero bad).elim) (fun _=>?_)
    refine At.bin (g.body.site 12) (add _ i) rfl ?_
    refine v.load (g.body.site 13) (t.links count) (show _ = t.child i from rfl) rfl rfl ?_
    refine At.jump (g.body.site 14) ?_
    exact At.rebase (ih i count i range) rfl

theorem worker (x : Needle v) (tree : Valid v) :
    ∃ (fuel a i : Nat) (hit : Option UInt64), Returns p pol fuel (Machine.frame q (input x)) m hit.isSome
      (args x a i hit) m ∧ Selected x a i hit := by
  have proof : Produces p pol (Machine.frame q (input x)) m (post x m) := by
    refine Produces.start g.body (n:=10) (s:=base x Bank.empty) ?_ rfl
    rcases tree with nil_|⟨_,t⟩
    · refine testZero (i:=v.root) (g.body.site 0) (by rw [nil_.1];decide) rfl ?_ (fun bad => (bad nil_.1).elim)
      intro _
      obtain ⟨none_,pos⟩ := (Window.whole x).empty nil_.2.2.symm
      refine At.set (g.body.site 1) 0 rfl ?_
      refine At.set (g.body.site 2) 0 rfl ?_
      exact At.finish (g.body.site 3) (args x 0 0 none) rfl ⟨_,_,_,rfl,rfl,rfl,.absent none_ (.fresh nil_ pos)⟩
    · refine testZero (g.body.site 0) (addr t) rfl (fun bad => (t.nonzero bad).elim) ?_
      intro _
      refine At.set (g.body.site 4) v.root.toUInt64 rfl ?_
      refine At.set (g.body.site 5) 1 rfl ?_
      exact At.rebase (descend g t 1 (Window.whole x)) rfl
  obtain ⟨n,_,_,_,ran,a,i,hit,rfl,rfl,rfl,h⟩ := proof
  exact ⟨n,a,i,hit,ran,h⟩

end Find

end Entry

end ViveProofs.Libraries.BTree
