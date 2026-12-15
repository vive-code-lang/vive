-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Branch.Progress

namespace ViveProofs.Libraries.BTree.Repack.Branch

variable {t : Size a (h+1) n}

theorem notRoot (sp : Space w a top n) (i : Nat) : address top i ≠ 20 := by
  have := sp.base; have := sp.node
  unfold address; omega

theorem Progress.space (q : Progress t s w lo top next z stop i (i+1)) (sp : Space w a top n)
    (low : i ≤ t.keys) : Space z (address top i) stop (t.len i) := by
  have first := sp.base
  have root := sp.node
  have last := t.childEnd top i low
  have lower := q.lower
  have bound := q.bound
  rw [t.nextBudget] at bound
  have rest := sp.rest
  refine ⟨by unfold address;omega,by omega,?_,q.size.symm ▸ sp.fit⟩
  rw [credit,if_neg (notRoot sp i),q.size]
  omega

theorem Progress.install (q : Progress t s w lo top next z stop i (i+1)) (sp : Space w a top n)
    (low : i ≤ t.keys) (sub : Built s z (address top i) stop (t.left lo i) (t.len i) h out used) :
    Progress t s w lo top next out used i i := by
  have base := sp.node
  have width := t.narrow
  have from_ := q.lower
  have full := t.childEnd top i low
  have own : top ≤ address top i := by unfold address; omega
  have forward := sub.lower
  have parent (j : Nat) (room : j < top) : out.map j = z.map j :=
    sub.outside j (by unfold area;omega)
  refine ⟨sub.id_.trans q.id_,sub.size.trans q.size,by omega,?_,sub.aligned.trans q.aligned,?_,?_,?_,?_,?_,?_⟩
  · have past := q.bound
    have now := sub.bound
    rw [t.nextBudget] at past
    rw [credit,if_neg (notRoot sp i)] at now
    omega
  · intro j off
    unfold area at off
    rw [sub.outside j (by unfold area;omega)]
    exact q.outside j (by unfold area;omega)
  · exact (parent _ (by omega)).trans q.header
  · intro j lt
    exact (parent _ (by omega)).trans (q.edge j lt)
  · intro j lt
    have left : address top j+20 ≤ address top i := by unfold address;omega
    refine (q.waiting j lt).move sub.size ?_
    intro k active
    exact sub.outside _ (by unfold area;omega)
  · intro j after before
    exact (parent _ (by omega)).trans (q.key j after before)
  intro j after before
  by_cases here : j=i
  · subst j
    refine ⟨sub.filled (notRoot sp i),fun v view => sub.tree v ⟨view.data,view.size,?_⟩⟩
    intro k hit
    exact view.same _ (by unfold area at *;omega)
  have right : address top i+20 ≤ address top j := by unfold address;omega
  have closed := t.childEnd top j before
  refine (q.kids _ (by omega) before).move sub.size forward ?_
  intro k active
  exact sub.outside k (by unfold area at *; omega)

end ViveProofs.Libraries.BTree.Repack.Branch
