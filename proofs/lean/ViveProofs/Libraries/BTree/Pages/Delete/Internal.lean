-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Delete.Extract

namespace ViveProofs.Libraries.BTree.Pages.Delete

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena} {x : Entry.Needle v} {w : Indices} {r l : Row} {c : Window} {point : Site}
  {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem exchange (g : Layout p q v.projection) (s : Neighbors w point c h l k r) (last : Bool)
    (width : w.size < UInt64.size) (fit : f < UInt64.size) (big : 5 ≤ w.map (donor point l r last).addr)
    (order : Binds v.toStore lo (point.tree c l k r).slots)
    (yes : x.rank=some (lo+(c.wrap (point.pair l k r)).stop point.pos)) :
    Runs p pol q m (if last then 29 else 38) (siblings x root w point f k)
      (post x root w (point.tree c l k r) (h+2) lo f m) := by
  obtain ⟨_,u,head,val,ran,size,done⟩ := extract (root:=root) (m:=m) (pol:=pol) g s last width fit big order yes
  have room := s.room width
  have := room.low
  have := room.bound
  have := room.root.size
  let at_ := point.parent+1+point.pos
  have bound : at_ < u.size := by unfold at_;omega
  let dst := if last then 23 else 27
  let edit (s : Bank) := ((s.set 0 u.slot).set 4 (reg head)).set dst (reg val)
  intro frame
  cases last <;>
    refine At.bin (g.body.site _) (add point.parent 1) rfl ?_ <;>
    refine At.bin (g.body.site _) (add (point.parent+1) point.pos) rfl ?_ <;>
    refine At.clear (g.body.site _) dst rfl ?_ <;>
    refine At.call g.links.extreme (g.body.site _) edit ran rfl (restore_three rfl (by simp) (by simp) (by simp [dst])) ?_ <;>
    refine Indices.store (g.body.site _) u (i:=at_) (j:=val) rfl rfl rfl bound (by omega) ?_ <;>
    refine At.write (g.body.site _) 5 k.toUInt64 rfl ?_ <;>
    exact At.finish (g.body.site _) (fields x (u.write at_ val) root head (some k)) rfl done

/-- Prefer a predecessor, then a successor. If both sibling
    roots have four keys, descend through their merged page. -/
theorem internal (g : Layout p q v.projection) (next : Loop p pol q m x root h) (s : Neighbors w point c h l k r)
    (width : w.size < UInt64.size) (fit : f < UInt64.size) (order : Binds v.toStore lo (point.tree c l k r).slots)
    (yes : x.rank=some (lo+(c.wrap (point.pair l k r)).stop point.pos)) :
    Runs p pol q m 27 (siblings x root w point f k) (post x root w (point.tree c l k r) (h+2) lo f m) := by
  have := s.left.hdr.size
  have := s.right.hdr.size
  intro frame
  refine Indices.load (g.body.site 27) w (i:=point.left) rfl rfl (by omega) (by omega) ?_
  refine At.lt (g.body.site 28) (i:=4) (by decide) (w.sized point.left) rfl rfl ?_ ?_
  · intro big
    exact At.rebase (exchange (root:=root) g s true width fit big order yes) rfl
  intro small
  refine Indices.load (g.body.site 36) w (i:=point.right) rfl rfl (by omega) (by omega) ?_
  refine At.lt (g.body.site 37) (i:=4) (by decide) (w.sized point.right) rfl rfl ?_ ?_
  · intro big
    exact At.rebase (exchange (root:=root) g s false width fit big order yes) rfl
  intro other
  have := s.left.hdr.count
  have := s.right.hdr.count
  have := s.lower
  exact At.rebase (combine g next s width fit (by omega) (by omega) order yes) rfl

end ViveProofs.Libraries.BTree.Pages.Delete
