-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Branch.Progress

namespace ViveProofs.Libraries.BTree.Repack.Branch

variable {t : Size a (h+1) n}

theorem Progress.done (q : Progress t s w lo top next out stop 0 0) (sp : Space w a top n) :
    Built s w a top lo n (h+1) out stop := by
  have floor : address top t.width ≤ stop := q.lower
  have low : top ≤ stop := by unfold address at floor; omega
  have width := t.narrow
  refine ⟨q.id_,q.size,low,by have := q.bound;omega,q.aligned,q.outside,?_,?_⟩
  · intro other
    rw [q.header]
    have min_ : 5 ≤ t.width := by simpa [minimum,other] using t.fanout.low
    unfold Size.keys;omega
  have pos := t.positive
  rcases q.kids with ⟨empty,_⟩|⟨r,y⟩
  · omega
  have rank := t.first lo
  have len := y.end_
  have count : r.count=t.keys := by have := y.count;omega
  refine ⟨r,by omega,rank ▸ y.keys,y.nodes,by rw [count];unfold Size.keys;omega,?_⟩
  intro u size read
  have view (j : Nat) (low : a≤j) (hi : j<a+20) := read j (.inl ⟨low,hi⟩)
  have room : Pages.Extent u a := ⟨by have := sp.base;omega,sp.addr,by rw [size,q.size];exact sp.full⟩
  refine ⟨⟨room,by omega,(view a (by omega) (by omega)).trans (q.header.trans count.symm),by omega⟩,?_,?_⟩
  · exact y.read.moved (fun _ low => view _ (by omega) (by omega)) (fun _ low _ => view _ (by omega) (by omega))
  exact y.kids _ size (fun j before after => read j (.inr ⟨before,after⟩))

end ViveProofs.Libraries.BTree.Repack.Branch
