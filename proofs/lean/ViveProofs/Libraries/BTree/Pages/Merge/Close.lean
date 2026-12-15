-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Merge.Code
import ViveProofs.Libraries.BTree.Pages.Border

namespace ViveProofs.Libraries.BTree.Pages.Merge

open Resident.Stable (Indices)
variable {x : Site} {w v t : Indices}

structure Closed (x : Site) (w v u : Indices) (free : Nat) : Prop where
  edit : Changed (full x v) u [x.parent,x.right]
  count : u.map x.parent = w.map x.parent - 1
  free_ : u.map x.right = free
  child : u.map (x.point+10) = w.map (x.point+10)
  border : ∀ h, Border w u x.parent h x.pos (w.map x.parent-1-x.pos) 1 0

theorem closed (room : x.Room w) (join_ : joined x w v) (shift : shifted x w v t) (fit : free < UInt64.size) :
    Closed x w v (close x w t free) free := by
  have added := fullEdit room join_
  have own := room.root.moved added.toSame
  have rhs := room.right.moved added.toSame
  have lo := room.low
  have hi := room.bound
  have nd := room.root.apart room.right room.pr
  unfold Apart at nd
  unfold shifted Site.point at shift
  let t' := t.write x.parent (w.map x.parent-1)
  have moved : Changed (full x v) t [x.parent,x.right] :=
    .move shift own (by simp) (by omega) (by omega) (by omega)
  have prev : Changed (full x v) t' [x.parent,x.right] :=
    moved.trans (.write (own.moved moved.toSame) (by simp) (by omega) (by omega))
  have size := (rhs.moved prev.toSame).size
  have base := (own.moved moved.toSame).size
  have bound := w.sized x.parent
  have header : (close x w t free).map x.parent = w.map x.parent-1 :=
    (t'.kept (Ne.symm room.pr)).trans (t.at_write (by omega) (by omega))
  have saved := added.kept x.parent room.root (by simpa using room.pl)
  have read (i : Nat) (low : x.parent < i) (high : i < x.parent+20) : (close x w t free).map i = t.map i :=
    (t'.kept (by omega)).trans (t.kept (by omega))
  have fixed (i : Nat) (here : x.parent < i ∧ i < x.parent+x.pos+1 ∨
      x.parent+10 ≤ i ∧ i ≤ x.parent+x.pos+10) : (close x w t free).map i = w.map i := by
    rw [read _ (by omega) (by omega),shift.kept (by omega) (by omega),saved _ (by omega) (by omega)]
  refine ⟨prev.trans (.write (rhs.moved prev.toSame) (by simp) (by omega) (by omega)),header,
    t'.at_write (by omega) fit,fixed _ (by unfold Site.point;omega),fun h => ?_⟩
  refine ⟨fun i low => fixed _ (by omega),fun i low _ => fixed _ (by omega),?_,?_⟩
  · intro i low
    rw [Nat.add_zero,read _ (by omega) (by omega),shift.key low (by omega),saved _ (by omega) (by omega)]
  intro i low _
  rw [Nat.add_zero,read _ (by omega) (by omega),shift.edge low (by omega),saved _ (by omega) (by omega)]

end ViveProofs.Libraries.BTree.Pages.Merge
