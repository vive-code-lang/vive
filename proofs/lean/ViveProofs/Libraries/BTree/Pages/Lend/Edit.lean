-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Lend.Model
import ViveProofs.Libraries.BTree.Pages.Neighbors

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Resident.Stable (Indices)
variable {x : Site} {w v t : Indices} {back : Bool}

theorem bounds (r : x.Room w) : x.parent < x.point+1 ∧ x.point+1 < x.parent+10 := by
  have := r.low
  have := r.bound
  unfold Site.point
  omega

def dirty (x : Site) (back : Bool) := [x.parent,child x back]

theorem extent (h : x.Room w) : Extent w (child x back) := by
  cases back
  · exact h.left
  exact h.right

theorem rightEdit (h : x.Room w) (slice : Sliced w v x.right (x.right+1) 4 (x.first w)) :
    Changed w v [x.right] :=
  .move slice h.right (by simp) (by omega) (by omega) (by split <;> omega)

theorem putEdit (h : x.Room w) (init : Changed w v (dirty x back)) : Changed w (put x back w v) (dirty x back) := by
  have dest := (extent (back:=back) h).moved init.toSame
  exact init.trans (.write dest (by simp [dirty]) (by cases back <;> simp [child,targetKey])
    (by cases back <;> simp [child,targetKey]))

theorem liftEdit (h : x.Room w) (init : Changed w v (dirty x back)) : Changed w (lift x back w v) (dirty x back) := by
  have prev := putEdit h init
  have := h.low
  have := h.bound
  exact prev.trans (.write (h.root.moved prev.toSame) (by simp [dirty])
    (by unfold Site.point;omega) (by unfold Site.point;omega))

theorem fillEdit (h : x.Room w) (init : Changed w v (dirty x back)) : Changed w (fill x back w v) (dirty x back) := by
  have prev := liftEdit h init
  unfold fill
  split
  · exact prev
  have dest := (extent (back:=back) h).moved prev.toSame
  exact prev.trans (.write dest (by simp [dirty]) (by cases back <;> simp [child,targetEdge])
    (by cases back <;> simp [child,targetEdge]))

theorem donor (h : x.Room w) (edit : Changed w v (dirty x back)) : Kept w v (sibling x back) := by
  cases back
  · exact edit.kept _ h.right (by simp [dirty,child,sibling,Ne.symm h.pr,Ne.symm h.lr])
  exact edit.kept _ h.left (by simp [dirty,child,sibling,Ne.symm h.pl,h.lr])

theorem wider (e : Changed w v (dirty x back)) : Changed w v x.addresses :=
  e.enlarge (by cases back <;> simp [dirty,child,Site.addresses])

theorem edited (h : x.Room w) (size : count x back w ≤ 9) (a : adjust x back w t) :
    Changed w t x.addresses := by
  cases back with
  | true =>
    obtain ⟨v,s,rfl⟩ := a
    exact wider (fillEdit h ((rightEdit h s).enlarge (by simp [dirty,child])))
  | false =>
    have e := wider (fillEdit (back:=false) h .refl)
    change w.map x.right ≤ 9 at size
    exact e.trans (.move a (h.right.moved e.toSame) (by simp [Site.addresses])
      (by omega) (by omega) (by split <;> omega))

theorem footprint (h : x.Room w) (size : count x back w ≤ 9) (g : result x back w v) : Changed w v x.addresses := by
  obtain ⟨t,a,rfl⟩ := g
  have e := edited h size a
  have src : Extent w (sibling x back) := by cases back <;> first | exact h.right | exact h.left
  have f : Changed w (t.write (sibling x back) (count x back w-1)) x.addresses :=
    e.trans (.write (src.moved e.toSame) (by cases back <;> simp [sibling,Site.addresses]) (by omega) (by omega))
  exact f.trans (.write ((extent (back:=back) h).moved f.toSame)
    (by cases back <;> simp [child,Site.addresses]) (by omega) (by omega))

end ViveProofs.Libraries.BTree.Pages.Lend
