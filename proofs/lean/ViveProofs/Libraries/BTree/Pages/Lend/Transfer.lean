-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Lend.Cells

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Resident.Stable (Indices)
variable {w t u : Indices} {x : Site}

private theorem opening (r : x.Room w) (a : adjust x true w t) : Cells x true w t := by
  obtain ⟨v,s,rfl⟩ := a
  have writes := assign (back:=true) r s.same
  have e := rightEdit r s
  have par := e.kept _ r.root (by simpa using r.pr)
  have chg := fillEdit r (e.enlarge (ys:=dirty x true) (by simp [dirty,child]))
  have old : Kept w (fill x true w v) x.left := donor r chg
  have sep := r.root.apart r.right r.pr
  unfold Apart at sep
  have := bounds r
  have key : targetKey x true = x.right+1 := rfl
  have link : targetEdge x true = x.right+10 := rfl
  refine ⟨writes.parent,writes.key,writes.link,?_,fun i lo hi _ _ => old i (by omega) hi,?_,?_,?_⟩
  · intro i lo hi ne
    exact (writes.kept _ ne (by omega) (by omega)).trans (par i lo hi)
  · intro off
    rw [writes.kept _ (by omega) (by omega) (.inl off),s.kept (by omega) (by omega)]
    exact off
  · intro i lo
    change i < 4 at lo
    change (fill x true w v).map (x.right+1+1+i)=w.map (x.right+1+i)
    rw [writes.kept _ (by omega) (by omega) (by omega),s.key lo (by omega)]
  intro i lo on
  change i ≤ 4 at lo
  change (fill x true w v).map (x.right+1+10+i)=w.map (x.right+10+i)
  rw [writes.kept _ (by omega) (by omega) (by omega),s.edge (by rw [if_neg on];omega) (by omega)]

private theorem closing (r : x.Room w) (cap : w.map x.right ≤ 9) (a : adjust x false w t) :
    Cells x false w t := by
  let v := fill x false w w
  change Sliced v t (x.right+1) x.right (w.map x.right-1) (x.first w) at a
  have writes := assign (back:=false) r (.refl _)
  have prev := fillEdit (back:=false) r .refl
  have own : Kept w v x.right := donor r prev
  have e : Changed v t [x.right] := .move a (r.right.moved prev.toSame) (by simp)
    (by omega) (by omega) (by split <;> omega)
  have p := e.kept _ (r.root.moved prev.toSame) (by simpa using r.pr)
  have l := e.kept _ (r.left.moved prev.toSame) (by simpa using r.lr)
  have sep := r.root.apart r.left r.pl
  unfold Apart at sep
  have := bounds r
  have key : targetKey x false = x.left+5 := rfl
  have link : targetEdge x false = x.left+15 := rfl
  refine ⟨(p _ (by omega) (by omega)).trans writes.parent,(l _ (by omega) (by omega)).trans writes.key,
    fun on => (l _ (by omega) (by omega)).trans (writes.link on),?_,?_,?_,?_,?_⟩
  · intro i lo hi ne
    exact (p i lo hi).trans (writes.kept _ ne (by omega) (by omega))
  · intro i lo hi k z
    exact (l i (by omega) hi).trans (writes.kept _ (by omega) k (.inr z))
  · intro off
    rw [a.kept (by omega) (by rw [if_pos off];omega),own _ (by omega) (by omega)]
    exact off
  · intro i lo
    change i < w.map x.right-1 at lo
    change t.map (x.right+1+i)=w.map (x.right+1+1+i)
    rw [a.key lo (by omega),own _ (by omega) (by omega)]
  intro i lo on
  change i ≤ w.map x.right-1 at lo
  change t.map (x.right+10+i)=w.map (x.right+1+10+i)
  rw [a.edge (by rw [if_neg on];omega) (by omega),own _ (by omega) (by omega)]

theorem transfer (r : x.Room w) (cap : count x back w ≤ 9) (done : result x back w u) :
    Cells x back w u ∧ u.map (sibling x back)=count x back w-1 ∧ u.map (child x back)=5 := by
  obtain ⟨t,a,rfl⟩ := done
  have initial : Cells x back w t := by
    cases back
    · exact closing r cap a
    exact opening r a
  have high : suffix x back w ≤ 8 := by
    cases back
    · change w.map x.right ≤ 9 at cap
      change w.map x.right-1 ≤ 8
      omega
    exact Nat.le_of_lt (by decide : 4 < 8)
  have last := update (back:=back) r (adjustSame a)
  exact ⟨initial.updated r high last,last.lend,last.receive⟩

end ViveProofs.Libraries.BTree.Pages.Lend
