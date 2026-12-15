-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Lend.Edit
import ViveProofs.Libraries.BTree.Pages.Lend.Finish

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {x : Site} {w : Indices} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private def saved (x : Site) (w v : Indices) (s : Bank) :=
  (ready x false w v s).set 13 (reg (x.first w))

private theorem shorten (g : Layout p q false) (r : x.Room w) (live : 1 ≤ w.map x.right) (width : w.map x.right ≤ 9)
    (eq : v=fill x false w w) : ∀ s, At p pol q 19 15 m (saved x w v s) (post x false w m) := by
  subst v
  have := (fillSame (x:=x) (back:=false) (v:=w) (w:=w)).size
  have := r.width
  have := r.right.size
  intro s
  refine At.bin (g.body.site 15) (add x.right 1) rfl ?_
  refine At.bin (g.body.site 16) (IndexedSort.subtract live) rfl ?_
  have room : Fits (fill x false w w) (x.right+1) x.right (w.map x.right-1) := ⟨by omega,by omega,by omega⟩
  obtain ⟨_,_,_,_,ran,u,rfl,rfl,rfl,a⟩ := Slice.worker (pol:=pol) (m:=m) g.proof room (w.sized (x.right+10))
  refine At.call g.slice (g.body.site 17) (fun s => s.set 0 u.slot) ran rfl (restore_set rfl) ?_
  exact At.rebase (stop g r a live) rfl

theorem right (g : Layout p q false) (r : x.Room w) (live : 1 ≤ w.map x.right) (width : w.map x.right ≤ 9) :
    Produces p pol (Machine.frame q (args x false w)) m (post x false w m) := by
  have ins := putEdit (back:=false) r .refl
  have rep := liftEdit (back:=false) r .refl
  have one : Kept w (put x false w w) x.right := donor r ins
  have two : Kept w (lift x false w w) x.right := donor r rep
  have := bounds r
  have := r.root.size
  have := r.left.size
  have := r.right.size
  have := r.width
  have := ins.size
  have := rep.size
  refine Produces.start g.body (n:=19) (s:=bank x false w Bank.empty) ?_ (initial x false w 14)
  refine Indices.load (g.body.site 0) w (i:=x.right) rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.body.site 1) (add x.parent x.pos) rfl ?_
  refine At.bin (g.body.site 2) (add x.left 5) rfl ?_
  refine At.bin (g.body.site 3) (add x.point 1) rfl ?_
  refine Indices.load (g.body.site 4) w (i:=x.point+1) rfl rfl (by omega) (by omega) ?_
  refine Indices.store (g.body.site 5) w (i:=x.left+5) (j:=x.slot w) rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.body.site 6) (add x.point 1) rfl ?_
  refine At.bin (g.body.site 7) (add x.right 1) rfl ?_
  refine Indices.load (g.body.site 8) (put x false w w) (i:=x.right+1) rfl rfl (by omega) (by omega) ?_
  rw [one _ (by omega) (by omega)]
  refine Indices.store (g.body.site 9) (put x false w w) (i:=x.point+1) (j:=up x false w)
    rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.body.site 10) (add x.right 10) rfl ?_
  refine Indices.load (g.body.site 11) (lift x false w w) (i:=x.right+10) rfl rfl (by omega) (by omega) ?_
  rw [two _ (by omega) (by omega)]
  have fit : x.first w < UInt64.size := w.sized _
  refine Resident.testEq (g.body.site 12) (i:=x.first w) (j:=0) rfl rfl fit (by decide) ?_ ?_
  · intro leaf
    exact At.rebase (shorten g r live width (v:=lift x false w w) (by simp [fill,leaf])) rfl
  intro on
  refine At.bin (g.body.site 13) (add x.left 15) rfl ?_
  refine Indices.store (g.body.site 14) (lift x false w w) (i:=x.left+15) (j:=x.first w)
    rfl rfl rfl (by omega) (by omega) ?_
  have eq : (lift x false w w).write (x.left+15) (x.first w) = fill x false w w := by
    simp [fill,on,edge,targetEdge]
  exact At.rebase (shorten g r live width eq) rfl

end ViveProofs.Libraries.BTree.Pages.Lend
