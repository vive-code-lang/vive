-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Merge.Code

namespace ViveProofs.Libraries.BTree.Pages.Merge

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
open WordCopy (subtract)

variable {x : Site} {w v : Indices} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private def copied (x : Site) (v : Indices) (free : Nat) (s : Bank) :=
  (bank x v free s).set 6 (reg x.point)

private theorem remove (g : Layout p q) (r : x.Room w) (j : joined x w v) :
    ∀ s, At p pol q 18 10 m (copied x v free s) (post x w free m) := by
  have edit := fullEdit r j
  have len := edit.size
  have own : v.size = w.size := by simpa [full] using len
  have keep := edit.kept _ r.root (by simpa using r.pl)
  have count := keep x.parent (by omega) (by omega)
  have hi := r.width
  have base := r.root.size
  have left := r.left.size
  have right := r.right.size
  have bound := r.bound
  have lo := r.low
  intro s
  refine Indices.store (g.body.site 10) v (i:=x.left) (j:=9) rfl rfl rfl (by omega) (by omega) ?_
  refine Indices.load (g.body.site 11) (full x v) (i:=x.parent) rfl rfl (by omega) (by omega) ?_
  rw [count]
  refine At.bin (g.body.site 12) (subtract (show 1 ≤ w.map x.parent by omega)) rfl ?_
  refine At.bin (g.body.site 13) (add x.point 1) rfl ?_
  refine At.bin (g.body.site 14) (subtract (show x.pos ≤ w.map x.parent-1 by omega)) rfl ?_
  have room : Fits (full x v) (x.point+1) x.point (w.map x.parent-1-x.pos) :=
    ⟨by omega,by unfold Site.point;omega,by unfold Site.point;omega⟩
  obtain ⟨_,_,_,_,ran,t,rfl,rfl,rfl,shift⟩ := Shift.worker (pol:=pol) (m:=m) g.t room
  refine At.call g.shift (g.body.site 15) (fun s => s.set 0 t.slot) ran rfl (restore_set rfl) ?_
  have size := shift.same.size
  refine Indices.store (g.body.site 16) t (i:=x.parent) (j:=w.map x.parent-1) rfl rfl rfl (by omega) (by omega) ?_
  refine Indices.store (g.body.site 17) (t.write x.parent (w.map x.parent-1)) (i:=x.right) (j:=free)
    rfl rfl rfl (by rw [Indices.size_write];omega) (by omega) ?_
  refine At.write (g.body.site 18) 5 x.right.toUInt64 rfl ?_
  exact At.finish (g.body.site 19) (args x (close x w t free) x.right) rfl ⟨_,rfl,rfl,rfl,v,t,j,shift,rfl⟩

theorem worker (g : Layout p q) (r : x.Room w) :
    Produces p pol (Machine.frame q (args x w free)) m (post x w free m) := by
  let initial := bank x w free Bank.empty
  have init : args x w free ++ Array.replicate 12 none = packed 18 initial := by
    refine Traversal.initialSlots (n:=6) _ initial rfl ?_ 12
    intro i low
    simp [initial,bank,Bank.empty,Bank.set,show 0≠i by omega,show 1≠i by omega,
      show 2≠i by omega,show 3≠i by omega,show 4≠i by omega,show 5≠i by omega]
  have hi := r.width
  have left := r.left.size
  have right := r.right.size
  have pos : x.point+1 < w.size := by
    have := r.root.size
    have := r.bound
    have := r.low
    unfold Site.point
    omega
  refine Produces.start g.body (n:=18) (s:=initial) ?_ init
  refine At.write (g.body.site 0) 17 4 rfl ?_
  refine At.bin (g.body.site 1) (add x.parent x.pos) rfl ?_
  refine At.bin (g.body.site 2) (add x.left 5) rfl ?_
  refine At.bin (g.body.site 3) (add x.point 1) rfl ?_
  refine Indices.load (g.body.site 4) w (i:=x.point+1) rfl rfl pos (by omega) ?_
  refine Indices.store (g.body.site 5) w (i:=x.left+5) (j:=x.slot w) rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.body.site 6) (add x.left 5) rfl ?_
  refine At.bin (g.body.site 7) (add x.right 10) rfl ?_
  have drop := downEdit r
  have len := drop.size
  refine Indices.load (g.body.site 8) (down x w) (i:=x.right+10) rfl rfl (by omega) (by omega) ?_
  rw [drop.kept _ r.right (by simpa using Ne.symm r.lr) _ (by omega) (by omega)]
  have room : Fits (down x w) x.right (x.left+5) 4 := ⟨by omega,by omega,by omega⟩
  obtain ⟨_,_,_,_,ran,v,rfl,rfl,rfl,j⟩ := Slice.worker (pol:=pol) (m:=m) g.s room (w.sized (x.right+10))
  refine At.call g.slice (g.body.site 9) (fun s => s.set 0 v.slot) ran rfl (restore_set rfl) ?_
  exact At.rebase (remove (free:=free) g r j) rfl

end ViveProofs.Libraries.BTree.Pages.Merge
