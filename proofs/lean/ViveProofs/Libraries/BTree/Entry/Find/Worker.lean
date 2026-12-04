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
    intro i hit count range u
    obtain ⟨none_,pos⟩ := range.empty (closed i count)
    have no : Selected x false _ i hit := .absent none_ (.leaf t marker count ⟨pos.symm,(closed i count).symm.trans pos.symm⟩)
    refine At.compute (g.body.site 2) 8 (add _ 10) rfl ?_
    refine v.load (g.body.site 3) (t.links (i:=0) (Nat.zero_le _)) marker rfl rfl ?_
    refine At.zero (g.body.site 4) 0 rfl (fun _=>?_) (fun bad=>(bad rfl).elim)
    exact At.finish (g.body.site 5) (args x _ i hit) rfl ⟨_,i,hit,rfl,rfl,no⟩
  | branch t _ _ kids ih =>
    refine node g t ?_
    intro i hit count range u
    have c := kids 0 (Nat.zero_le _)
    have d := kids i count
    refine At.compute (g.body.site 2) 8 (add _ 10) rfl ?_
    refine v.load (g.body.site 3) (t.links (i:=0) (Nat.zero_le _)) (show _ = t.child 0 from rfl) rfl rfl ?_
    refine testZero (g.body.site 4) (addr c) rfl (fun bad=>(c.nonzero bad).elim) (fun _=>?_)
    refine At.compute (g.body.site 6) 8 (add _ i) rfl ?_
    refine v.load (g.body.site 7) (t.links count) (show _ = t.child i from rfl) rfl rfl ?_
    refine testZero (g.body.site 8) (addr d) rfl (fun bad=>(d.nonzero bad).elim) (fun _=>?_)
    refine At.write (g.body.site 10) 4 (t.child i).toUInt64 rfl (At.jump (g.body.site 11) ?_)
    exact At.rebase (ih i count i hit range) rfl

theorem fresh (no : v.root=0 ∧ v.nodes.size=0 ∧ v.n=0) (j : Nat) (old : UInt64) (s : Bank) :
    PC p q pol m x 0 j old 1 s := by
  obtain ⟨none_,pos⟩ := (Window.whole x).empty no.2.2.symm
  obtain ⟨_,ran⟩ := Scan.fresh (m:=m) (pol:=pol) (x:=x) g.scanJob no.2.1 j old
  refine At.call g.scan (g.body.site 1) (·.put 5 0) ran rfl (by exact Nat.le_refl 6) (restore_set (by simp) rfl) ?_
  refine At.write (g.body.site 2) 8 10 rfl ?_
  refine v.eof (g.body.site 3) no.2.1 rfl rfl ?_
  exact At.finish (g.body.site 5) (args x 0 0 old) rfl ⟨_,_,_,rfl,rfl,.absent none_ (.fresh no pos)⟩

theorem worker (x : Needle v) (tree : Valid v) :
    ∃ fuel b a i hit, Returns p pol fuel (Machine.frame q (args x 0 0 0)) m b (args x a i hit) m ∧ Selected x b a i hit := by
  have all : ∀ s, PC p q pol m x v.root 0 0 1 s := by
    rcases tree with nil_|⟨_,t⟩
    · rw [nil_.1];exact fresh g nil_ 0 0
    · exact descend g t 0 0 (Window.whole x)
  have proof : Produces p pol (Machine.frame q (args x 0 0 0)) m (post x m) := by
    refine Produces.start g.body (n:=10) (s:=base x 0 0 0 Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 4 v.root.toUInt64 rfl ?_
    exact At.rebase all rfl
  obtain ⟨n,b,_,_,ran,a,i,hit,rfl,rfl,h⟩ := proof
  exact ⟨n,b,a,i,hit,ran,h⟩

end Find

end Entry

end ViveProofs.Libraries.BTree
