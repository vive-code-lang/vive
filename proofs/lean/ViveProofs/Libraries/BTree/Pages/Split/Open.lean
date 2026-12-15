-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Split.Edit
import ViveProofs.Libraries.BTree.Pages.Border

namespace ViveProofs.Libraries.BTree.Pages.Split

open Resident.Stable (Indices)
variable {w v t u : Indices} {x : Site}

structure Parent (x : Site) (w u : Indices) : Prop where
  count : u.map x.parent = w.map x.parent+1
  key : u.map (x.point+1) = w.map (x.left+5)
  left : u.map (x.point+10) = w.map (x.point+10)
  right : u.map (x.point+11) = x.right
  border : ∀ h, Border w u x.parent h x.pos (w.map x.parent-x.pos) 0 1

theorem openRow (h : Room w x) (cp : sliced x w v) (gap : shifted x w v t) : Parent x w (finish x w t) := by
  let a := t.write (x.point+1) (w.map (x.left+5))
  let b := promote x w t
  let c := b.write x.left 4
  let d := c.write x.right 4
  have prev := both h cp gap
  have size := prev.size
  have room := h.root.size
  have width := h.width
  have rhs := h.right.size
  have apart := h.root.apart h.right h.pr
  have dist := h.root.apart h.left h.pl
  unfold Apart at apart dist
  have lo := h.low
  have hi := h.bound
  have where_ : x.point=x.parent+x.pos := rfl
  have aSize : a.size=t.size := Indices.size_write
  have dSize : d.size=t.size := by simp [d,c,b,promote]
  have read (i : Nat) (low : x.parent < i) (high : i < x.parent+20) : (finish x w t).map i = b.map i :=
    (d.kept (by omega)).trans ((c.kept (by omega)).trans (b.kept (by omega)))
  have old (i : Nat) (low : x.parent < i) (high : i < x.parent+20) (key : x.point+1 ≠ i) (edge : x.point+11 ≠ i) :
      (finish x w t).map i = t.map i :=
    (read i low high).trans ((a.kept edge).trans (t.kept key))
  have saved := (copyEdit h cp).kept x.parent h.root (by simp [h.pr])
  unfold shifted Site.point at gap
  have fixed (i : Nat) (here : x.parent < i ∧ i ≤ x.point ∨
      x.parent+10 ≤ i ∧ i ≤ x.point+10) : (finish x w t).map i = w.map i := by
    rw [old _ (by omega) (by omega) (by omega) (by omega),
      gap.kept (by omega) (by omega),saved _ (by omega) (by omega)]
  refine ⟨d.at_write (by omega) (by omega),?_,fixed _ (by omega),?_,fun height => ?_⟩
  · exact (read _ (by omega) (by omega)).trans ((a.kept (by omega)).trans (t.at_write (by omega) (w.sized _)))
  · exact (read _ (by omega) (by omega)).trans (a.at_write (by omega) (by omega))
  refine ⟨fun i low => fixed _ (by omega),fun i low _ => fixed _ (by omega),?_,?_⟩
  · intro i low
    rw [Nat.add_zero,old _ (by omega) (by omega) (by omega) (by omega),gap.key low (by omega),
      saved _ (by omega) (by omega)]
  intro i low _
  rw [Nat.add_zero,old _ (by omega) (by omega) (by omega) (by omega),gap.edge low (by omega),
    saved _ (by omega) (by omega)]

end ViveProofs.Libraries.BTree.Pages.Split
