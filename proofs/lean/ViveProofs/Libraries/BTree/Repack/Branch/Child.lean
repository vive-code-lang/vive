-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Branch.Progress

namespace ViveProofs.Libraries.BTree.Repack.Branch

open Pages
open Resident.Stable (Indices)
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
  refine ⟨by unfold address;omega,by omega,?_,q.size.symm ▸ sp.fit,by have := sp.aligned;unfold address;omega,q.aligned.trans sp.aligned⟩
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
  have step : address top (i+1) = address top i+20 := by unfold address;omega
  have tail_ : Finished t s out lo top stop (i+1) :=
    q.kids.move sub.size (fun j hit => sub.outside _ (by unfold area;omega))
  obtain ⟨r,g⟩ := sub.layout
  let x := r.part (address top i)
  have len : x.slots.length=t.len i := g.length
  have ready (u : Indices) (same : u.size=out.size)
      (cells : ∀ j, address top i≤j → j<used → u.map j=out.map j) : Family u (h+1) (.one x) := by
    have node := g.block u same (fun _ hit => cells _ (by unfold area at hit;omega) (by unfold area at hit;omega))
    have bound : 4≤u.map (address top i) := by
      rw [cells _ (by omega) (by omega)]
      exact sub.filled (notRoot sp i)
    exact .one ⟨node.live,fun _ => bound⟩
  have read : Read out (a+i) (h+1) (.one x) := by
    apply Read.one
    intro _
    rw [show a+i+10=a+10+i by omega]
    exact (parent _ (by omega)).trans (q.edge _ low)
  have root : Inventory [address top i] (address top i) (address top (i+1)) :=
    step.symm ▸ .one (q.space sp low).addr
  refine .inr ?_
  rcases tail_ with ⟨last,end_⟩|⟨rr,tail_⟩
  · have final : i=t.keys := by unfold Size.keys;omega
    have rank := t.endRank lo
    rw [←final] at rank
    have ends : t.left lo i+x.slots.length=lo+n := by rw [len];exact rank
    exact ⟨.one x,final,ends,g.keys,(end_.symm ▸ root).append g.nodes,read,ready⟩
  have count := tail_.count
  have next := t.middle lo i
  have stop_ := tail_.end_
  let slot := s.slot (t.right lo i)
  have sep : out.map (a+i+1)=slot := by
    rw [show a+i+1=a+1+i by omega]
    exact (parent _ (by omega)).trans (q.key _ (by omega) (by omega))
  refine ⟨.more x slot rr,by simp only [Row.count];omega,?_,?_,?_,?_,?_⟩
  · simp only [Row.slots,List.length_append,List.length_cons,len]
    unfold Size.right at next
    omega
  · have keys : Binds s (t.right lo i+1) rr.slots := next ▸ tail_.keys
    exact g.keys.append (by rw [g.length];exact keys.cons)
  · have page := root.append (tail_.nodes.append g.nodes)
    exact page.permute (.cons _ (show (rr.pages++r.pages).Perm (r.pages++rr.pages) from List.perm_append_comm))
  · exact read.join sep (by change Read out (a+i+1) _ _;rw [Nat.add_assoc];exact tail_.read)
  intro u size cells
  exact (ready u size cells).join (tail_.kids u size (fun j start end_ => cells j (by omega) (by omega)))

end ViveProofs.Libraries.BTree.Repack.Branch
