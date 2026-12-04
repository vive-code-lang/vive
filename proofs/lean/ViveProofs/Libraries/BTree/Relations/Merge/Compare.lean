-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Merge.Load

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Merge

open Resident.Stable.Scratch (retire)

def Follow (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) :=
  i < t.a.n → j < t.b.n → Compare p q pol m t w (i+1) j ∧ Need p q pol m t w i (j+1) ∧ Entry p q pol m t w (i+1) (j+1)

theorem test (site : q.code[pc]? = some (.step op y z)) (ok : Bool) (read_ : runOp pol (packed n s) m op = .ok ⟨ok,packed n s,m⟩)
    (next_ : At p pol q n (if ok then y else z) m s P) : At p pol q n pc m s P := At.advance site read_ next_

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {t : Trees} {w : Bool} {i j : Nat} {a b : Tape}
  (g : Layout p q t.a.projection) (ca : Prepared t.a 0 a (i+1)) (cb : Prepared t.b 0 b (j+1))

include g ca cb

private theorem less (go : Compare p q pol m t w (i+1) j) (cmp : t.tieRank i j 0) (s : Bank) :
    PC p q pol m t w i j a b 11 ((pair_ t w i j a b s).put 10 0) := by
  have eq : t.holds w i j ↔ w = false ∧ t.holds w (i+1) j := Trees.less cmp ca.bound
  refine test (g.body.site 11) true rfl ?_
  refine At.clear (g.body.site 37) 8 rfl (At.jump (g.body.site 38) ?_)
  refine wanted (g.body.site 12) w rfl ?_ ?_
  · intro yes
    have no : ¬t.holds w i j := fun h => Bool.noConfusion (yes.symm.trans (eq.mp h).1)
    refine At.clear (g.body.site 41) 9 rfl (At.jump (g.body.site 42) (At.jump (g.body.site 18) ?_))
    exact At.rebase (finishFalse g no (i+1) (j+1)) rfl
  intro disjoint
  have tail_ : t.holds w i j ↔ t.holds w (i+1) j := ⟨fun h => (eq.mp h).2,fun h => eq.mpr ⟨disjoint,h⟩⟩
  refine testZero (g.body.site 13) (left_fit t.a (i+1)) rfl ?_ ?_
  · intro zero_
    refine At.clear (g.body.site 43) 9 rfl (At.jump (g.body.site 44) (At.jump (g.body.site 17) ?_))
    exact At.rebase (finishTrue g (tail_.mpr (Trees.empty (spent_of zero_))) (i+1) (j+1)) rfl
  intro pos
  have lt := live_of pos
  obtain ⟨_,u,read_,next_,same⟩ := Read.worker (pol:=pol) (m:=m) g.read_Job ca lt
  let val := path t.a (i+1+1) u
  refine At.call g.read_ (g.body.site 14) (fun x => (x.set 6 (some val)).set 8 (ref (t.a.key (i+1)))) read_ rfl
    (by exact Nat.le_refl 3) (restore_pair (by simp) (by simp) rfl) ?_
  refine At.compute (g.body.site 15) 2 (decrement lt) rfl (At.jump (g.body.site 16) ?_)
  refine At.weaken (At.rebase (go u b next_ cb) rfl) ?_
  exact fun _ _ _ => transport tail_ same (.refl _)

private theorem both (go : Entry p q pol m t w (i+1) (j+1)) (cmp : t.tieRank i j 1) (s : Bank) :
    PC p q pol m t w i j a b 11 ((pair_ t w i j a b s).put 10 1) := by
  have eq : t.holds w i j ↔ w = true ∧ t.holds w (i+1) (j+1) := Trees.both (Trees.equal_ cmp) ca.bound cb.bound
  refine test (g.body.site 11) false rfl ?_
  refine At.clear (g.body.site 39) 9 rfl (At.jump (g.body.site 40) ?_)
  refine test (g.body.site 19) true rfl ?_
  refine At.clear (g.body.site 47) 8 rfl (At.jump (g.body.site 48) ?_)
  refine wanted (g.body.site 21) w rfl ?_ ?_
  · intro yes
    have tail_ : t.holds w i j ↔ t.holds w (i+1) (j+1) := ⟨fun h => (eq.mp h).2,fun h => eq.mpr ⟨yes,h⟩⟩
    refine At.weaken (At.rebase (go a b ca cb) rfl) ?_
    exact fun _ _ _ => transport tail_ (.refl _) (.refl _)
  intro no
  exact At.rebase (finishFalse g (fun h => Bool.noConfusion (no.symm.trans (eq.mp h).1)) (i+1) (j+1)) rfl

private theorem more (go : Need p q pol m t w i (j+1)) (cmp : t.tieRank i j 2) (s : Bank) :
    PC p q pol m t w i j a b 11 ((pair_ t w i j a b s).put 10 2) := by
  refine test (g.body.site 11) false rfl ?_
  refine At.clear (g.body.site 39) 9 rfl (At.jump (g.body.site 40) ?_)
  refine test (g.body.site 19) false rfl (At.jump (g.body.site 20) ?_)
  refine At.weaken (At.rebase (go a b ca cb) rfl) ?_
  exact fun _ _ _ => transport (Trees.greater cmp cb.bound) (.refl _) (.refl _)

omit ca cb in
theorem pairStep (next_ : Follow p q pol m t w i j) : Compare p q pol m t w i j := by
  intro a b ca cb s
  have l : i < t.a.n := ca.bound
  have r : j < t.b.n := cb.bound
  obtain ⟨left_,right_,move_⟩ := next_ l r
  obtain ⟨_,tag,ran,cmp⟩ := g.rankJob pol m _ (t.b.key j) (t.a.valid i l) (by rw [t.order];exact t.b.valid j r)
  refine At.write (g.body.site 9) 10 1 rfl ?_
  refine At.call g.rank (g.body.site 10) (·.put 10 tag) ran rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  rcases cmp.values with rfl|rfl|rfl
  · exact At.rebase (less g ca cb left_ cmp) rfl
  · exact At.rebase (both g ca cb move_ cmp) rfl
  · exact At.rebase (more g ca cb right_ cmp) rfl

end Merge

end Relations

end ViveProofs.Libraries.BTree
