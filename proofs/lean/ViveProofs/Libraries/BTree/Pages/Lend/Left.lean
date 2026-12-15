-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Lend.Edit
import ViveProofs.Libraries.BTree.Pages.Lend.Finish

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {x : Site} {w v : Indices} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private def space (x : Site) (w v : Indices) (s : Bank) :=
  ((ready x true w v s).set 6 (reg (x.point+1))).set 7 (reg (x.first w))

private theorem exchange (g : Layout p q true) (r : x.Room w) (live : 1 ≤ w.map x.left) (width : w.map x.left ≤ 9)
    (a : Sliced w v x.right (x.right+1) 4 (x.first w)) :
    ∀ s, At p pol q 20 7 m (space x w v s) (post x true w m) := by
  have opened := rightEdit r a
  have init : Changed w v (dirty x true) := opened.enlarge (by simp [dirty,child])
  have ins := putEdit r init
  have rep := liftEdit r init
  have src : Kept w v x.parent := opened.kept _ r.root (by simpa using r.pr)
  have one : Kept w (put x true w v) x.left := donor r ins
  have two : Kept w (lift x true w v) x.left := donor r rep
  have := bounds r
  have := r.root.size
  have := r.left.size
  have := r.right.size
  have := r.width
  have := opened.size
  have := ins.size
  have := rep.size
  intro s
  refine At.bin (g.body.site 7) (add x.right 1) rfl ?_
  refine Indices.load (g.body.site 8) v (i:=x.point+1) rfl rfl (by omega) (by omega) ?_
  rw [src _ (by omega) (by omega)]
  refine Indices.store (g.body.site 9) v (i:=x.right+1) (j:=x.slot w) rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.body.site 10) (add x.left (w.map x.left)) rfl ?_
  refine Indices.load (g.body.site 11) (put x true w v) (i:=x.left+w.map x.left) rfl rfl (by omega) (by omega) ?_
  rw [one _ (by omega) (by omega)]
  refine Indices.store (g.body.site 12) (put x true w v) (i:=x.point+1) (j:=up x true w)
    rfl rfl rfl (by omega) (by omega) ?_
  have fit : x.first w < UInt64.size := w.sized _
  refine Resident.testEq (g.body.site 13) (j:=0) rfl rfl fit (by decide) ?_ ?_
  · intro leaf
    have done : adjust x true w (lift x true w v) := ⟨v,a,by simp [fill,leaf]⟩
    exact At.rebase (stop g r done live) rfl
  intro on
  refine At.bin (g.body.site 14) (add x.right 10) rfl ?_
  refine At.bin (g.body.site 15) (add x.left 10) rfl ?_
  refine At.bin (g.body.site 16) (add (x.left+10) (w.map x.left)) rfl ?_
  refine Indices.load (g.body.site 17) (lift x true w v) (i:=x.left+10+w.map x.left) rfl rfl (by omega) (by omega) ?_
  rw [two _ (by omega) (by omega)]
  refine Indices.store (g.body.site 18) (lift x true w v) (i:=x.right+10) (j:=edge x true w)
    rfl rfl rfl (by omega) (by omega) ?_
  have done : adjust x true w ((lift x true w v).write (x.right+10) (edge x true w)) :=
    ⟨v,a,by simp [fill,on,targetEdge]⟩
  exact At.rebase (stop g r done live) rfl

theorem left (g : Layout p q true) (r : x.Room w) (live : 1 ≤ w.map x.left) (width : w.map x.left ≤ 9) :
    Produces p pol (Machine.frame q (args x true w)) m (post x true w m) := by
  have := r.left.size
  have := r.right.size
  have := r.width
  refine Produces.start g.body (n:=20) (s:=bank x true w Bank.empty) ?_ (initial x true w 15)
  refine At.write (g.body.site 0) 19 4 rfl ?_
  refine Indices.load (g.body.site 1) w (i:=x.left) rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.body.site 2) (add x.parent (x.pos+1)) rfl ?_
  refine At.bin (g.body.site 3) (add x.right 10) rfl ?_
  refine Indices.load (g.body.site 4) w (i:=x.right+10) rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.body.site 5) (add x.right 1) rfl ?_
  have room : Fits w x.right (x.right+1) 4 := ⟨r.width,by omega,by omega⟩
  obtain ⟨_,_,_,_,ran,v,rfl,rfl,rfl,a⟩ := Slice.worker (pol:=pol) (m:=m) g.proof room (w.sized (x.right+10))
  refine At.call g.slice (g.body.site 6) (fun s => s.set 0 v.slot) ran rfl (restore_set rfl) ?_
  exact At.rebase (exchange g r live width a) rfl

end ViveProofs.Libraries.BTree.Pages.Lend
