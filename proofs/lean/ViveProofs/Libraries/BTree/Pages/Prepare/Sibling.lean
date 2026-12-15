-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Prepare.Call

namespace ViveProofs.Libraries.BTree.Pages.Prepare

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {x : Site} {w : Indices} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

theorem right (g : Layout p q) (s : Neighbors w x c h l k r) (width : w.size < UInt64.size)
    (fit : free < UInt64.size) (four : w.map x.left=4) :
    Runs p pol q m 21 (focus w x.parent x.pos free x.left)
      (post w x.parent h (c.wrap (x.pair l k r)) x.pos free m) := by
  have room := s.room width
  have := room.root.size
  have := room.right.size
  have := room.low
  have := room.bound
  have loc : x.parent+10+x.pos+1=x.point+11 := by unfold Site.point;omega
  intro frame
  refine At.bin (g.body.site 21) (add (x.parent+10+x.pos) 1) rfl ?_
  refine Indices.load (g.body.site 22) w (i:=x.parent+10+x.pos+1) rfl rfl (by omega) (by omega) ?_
  rw [loc,s.edges.2]
  refine Indices.load (g.body.site 23) w (i:=x.right) rfl rfl (by omega) (by omega) ?_
  refine At.lt (g.body.site 24) (i:=4) (by decide) (w.sized x.right) rfl rfl ?_ ?_
  · intro live
    exact At.rebase (borrow (free:=free) (back:=false) g s width four live) rfl
  intro small
  have := s.lower
  have := s.left.hdr.count
  have := s.right.hdr.count
  exact At.rebase (combine (back:=false) g s width fit (by omega) (by omega)) rfl

/-- Try the left sibling first. If it cannot lend and a right
    sibling exists, continue with the right sibling. -/
theorem left (g : Layout p q) (s : Neighbors w x c h l k r) (width : w.size < UInt64.size)
    (fit : free < UInt64.size) (four : w.map x.right=4)
    (tryRight : x.pos+1 < w.map x.parent → Runs p pol q m 21 (focus w x.parent (x.pos+1) free x.right)
      (post w x.parent h (c.wrap (x.pair l k r)) (x.pos+1) free m)) :
    Runs p pol q m 8 (focus w x.parent (x.pos+1) free x.right)
      (post w x.parent h (c.wrap (x.pair l k r)) (x.pos+1) free m) := by
  have room := s.room width
  have := room.root.size
  have := room.left.size
  have := room.low
  have := room.bound
  have loc : x.parent+10+(x.pos+1)-1=x.point+10 := by unfold Site.point;omega
  intro frame
  refine At.bin (g.body.site 8) (IndexedSort.subtract (show 1 ≤ x.parent+10+(x.pos+1) by omega)) rfl ?_
  refine Indices.load (g.body.site 9) w (i:=x.parent+10+(x.pos+1)-1) rfl rfl (by omega) (by omega) ?_
  rw [loc,s.edges.1]
  refine Indices.load (g.body.site 10) w (i:=x.left) rfl rfl (by omega) (by omega) ?_
  refine At.lt (g.body.site 11) (i:=4) (by decide) (w.sized x.left) rfl rfl ?_ ?_
  · intro live
    exact At.rebase (borrow (free:=free) (back:=true) g s width four live) rfl
  intro small
  refine Indices.load (g.body.site 15) w (i:=x.parent) rfl rfl (by omega) (by omega) ?_
  refine Resident.testEq (g.body.site 16) (i:=x.pos+1) rfl rfl (by omega) (w.sized x.parent) ?_ ?_
  · intro _
    have := s.lower
    have := s.left.hdr.count
    have := s.right.hdr.count
    exact At.rebase (combine (back:=true) g s width fit (by omega) (by omega)) rfl
  intro next
  exact At.rebase (tryRight (by omega)) rfl

end ViveProofs.Libraries.BTree.Pages.Prepare
