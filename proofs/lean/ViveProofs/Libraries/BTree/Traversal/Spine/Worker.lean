-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Spine.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Spine

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {P : Post}
  {root a l h z : Nat} (w : Layout p q) (g : Region) {t : Node g.v a l h}

include w

private theorem leaf (marker : t.child 0 = 0) (stop : ∀ i, i ≤ t.count → t.left i = t.right i) :
    Transfer p pol q g root t 1 m P := by
  intro s ready nz _ after u
  let i := edge g.r t.count
  have eq := stop i (edge_low t g.r)
  have closed : rest g.r (t.left i) (t.right i) = first g.r (t.left i) (t.right i) := by rw [eq]; simp [first,rest]
  have first_ : g.at_ (t.rank (leading g.r t.count)) = g.first l h :=
    (begin_ t g.r nz).symm.trans (closed.trans (outer t g.r))
  refine At.compute (w.body.site 7) 8 (add a 10) rfl ?_
  refine g.v.load (w.body.site 8) (t.links (Nat.zero_le _)) marker rfl rfl ?_
  refine At.zero (w.body.site 9) 0 rfl (fun _ => ?_) (by simp)
  exact At.rebase (done w g (after s (first_ ▸ ready) .refl)) rfl

private theorem branch (live : t.child 0 ≠ 0)
    (more : ∀ i, i ≤ t.count → Route p pol q g root (t.child i) (t.left i) (t.right i) z m P) :
    Transfer p pol q g root t (z+1) m P := by
  intro s ready nz room after u
  let i := edge g.r t.count
  have last : g.rest (t.left i) (t.right i) = g.at_ (t.rank (leading g.r t.count)) := begin_ t g.r nz
  have start_ : g.first (t.left i) (t.right i) = g.first l h := outer t g.r
  have next := more i (edge_low t g.r) s (last ▸ ready) (fun _ => room) (start_ ▸ after)
  refine At.compute (w.body.site 7) 8 (add a 10) rfl ?_
  refine g.v.load (w.body.site 8) (t.links (Nat.zero_le _)) (show g.v.cell _ = t.child 0 from rfl) rfl rfl ?_
  refine testZero (w.body.site 9) (show t.child 0 < UInt64.size from g.v.nodes.sized _) rfl (fun hit => (live hit).elim) (fun _ => ?_)
  refine At.zero (w.body.site 10) g.r rfl ?_ ?_
  · intro left
    rw [show i = 0 by simp [i,edge,left]] at next
    exact At.rebase next rfl
  · intro right
    rw [show i = t.count by simp [i,edge,right]] at next
    refine At.compute (w.body.site 11) 8 (add (a+10) t.count) rfl ?_
    refine g.v.load (w.body.site 12) (t.links (Nat.le_refl _)) (show g.v.cell _ = t.child _ from rfl) rfl rfl
      (At.jump (w.body.site 13) ?_)
    exact At.rebase next rfl

private theorem walk (tree : Tree g.v a l h z) : Route p pol q g root a l h z m P := by
  induction tree with
  | leaf t marker stop =>
    exact header w g (.leaf marker stop) (fun zero => by simpa [Node.left,Node.right,zero] using stop 0 (Nat.zero_le _))
      (leaf w g marker stop)
  | branch t live full kids ih =>
    exact header w g (.branch live full kids) (by omega) (branch w g (kids 0 (Nat.zero_le _)).nonzero ih)

def result (g : Region) (a : Nat) (s : Tape) (k : Nat) (m : Memory) : Post := fun ok fields after =>
  ∃ out, ok = true ∧ fields = args g a out ∧ after = m ∧ g.Ready out k ∧ g.Changed s out

def Complete (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (g : Region) (a : Nat) (s : Tape) (k : Nat) :=
  ∃ cost out, Returns p pol cost (Machine.frame q (args g a s)) m true (args g a out) m ∧ g.Ready out k ∧ g.Changed s out

theorem worker (s : Tape) (tree : Tree g.v a l h z ∨ (a = 0 ∧ l = h)) (ready : g.Ready s (g.rest l h))
    (room : l < h → g.space s z) : Complete p pol q m g a s (g.first l h) := by
  have run_ : Produces p pol (Machine.frame q (args g a s)) m (result g a s (g.first l h) m) := by
    have post : Expect g a (g.first l h) s m (result g a s (g.first l h) m) :=
      fun out valid edit => ⟨out,rfl,rfl,rfl,valid,edit⟩
    refine Produces.start w.body (n:=9) (s:=base g a s Bank.empty) ?_ rfl
    refine At.write (w.body.site 0) 6 a.toUInt64 rfl ?_
    rcases tree with yes | ⟨rfl,eq⟩
    · exact walk w g yes s ready room post Bank.empty
    · have same : g.rest l h = g.first l h := by simp [Region.first,Region.rest,first,rest,eq]
      refine At.zero (w.body.site 1) 0 rfl (fun _ => ?_) (by simp)
      exact At.rebase (done w g (post s (same ▸ ready) .refl)) rfl
  obtain ⟨n,_,_,_,ran,out,rfl,rfl,rfl,answer⟩ := run_
  exact ⟨n,out,ran,answer⟩

end Spine

end Traversal

end ViveProofs.Libraries.BTree
