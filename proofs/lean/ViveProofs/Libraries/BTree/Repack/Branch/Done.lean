-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Branch.Progress

namespace ViveProofs.Libraries.BTree.Repack.Branch

variable {t : Size a (h+1) n}

theorem Progress.done (q : Progress t s w lo top next out stop 0 0) (sp : Space w a top n) (last : lo+n ≤ s.n) :
    Built s w a top lo n (h+1) out stop := by
  have floor : address top t.width ≤ stop := q.lower
  have low : top ≤ stop := by unfold address at floor; omega
  have width := t.narrow
  have end_ := t.endRank lo
  refine ⟨q.id_,q.size,low,by have := q.bound;omega,q.aligned,q.outside,?_,?_⟩
  · intro other
    rw [q.header]
    have min_ : 5 ≤ t.width := by simpa [minimum,other] using t.fanout.low
    unfold Size.keys;omega
  intro v view
  let node : Node v a lo (lo+n) :=
    { range := by omega
      last := by rw [view.data]; exact last
      addr_ := by have := sp.base;omega
      size := by rw [view.size,q.size]; exact sp.full
      count := t.keys
      width := width
      header := (view.root (i:=a) (by omega) (by omega)).trans q.header
      rank := t.right lo
      inside := by
        intro i lt
        have := t.ranks lo (Nat.le_of_lt lt)
        have := t.rankOrder lo lt
        omega
      ordered := fun _ _ lt _ => t.rankOrder lo lt
      binding := by
        intro i lt
        rw [view.root (by omega) (by omega),view.data]
        exact q.key _ (by omega) lt }
  have edge (i : Nat) (lt : i ≤ t.keys) : node.child i = address top i :=
    (view.root (i:=a+10+i) (by omega) (by omega)).trans (q.edge _ lt)
  have childView (i : Nat) (lt : i ≤ t.keys) : View s out (address top i) (address top t.width) stop v := by
    have inside := t.childEnd top i lt
    refine ⟨view.data,view.size,fun j hit => view.same j ?_⟩
    unfold area address at *
    omega
  have count : 0 < node.count := by change 0 < t.keys;have := t.positive; unfold Size.keys;omega
  refine Tree.branch node count ?_ ?_
  · intro i lt
    rw [edge i lt,(childView i lt).root (by omega) (by omega)]
    exact (q.kids _ (by omega) lt).filled
  intro i lt
  change i ≤ t.keys at lt
  have left : node.left i = t.left lo i := by
    change (if i=0 then lo else t.right lo (i-1)+1) = _
    cases i with
    | zero => simp [t.first]
    | succ i => simp [t.middle]
  have right : node.right i = t.right lo i := by
    change (if i < t.keys then t.right lo i else lo+n) = _
    split
    · rfl
    have : i = t.keys := by omega
    rw [this,end_]
  rw [edge i lt,left,right]
  exact (q.kids _ (by omega) lt).tree v (childView i lt)

end ViveProofs.Libraries.BTree.Repack.Branch
