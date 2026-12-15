-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Delete.Descend

namespace ViveProofs.Libraries.BTree.Pages.Delete

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena} {x : Entry.Needle v} {w : Indices} {r l : Row} {c : Window} {point : Site}
  {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def siblings (x : Entry.Needle v) (root : Nat) (w : Indices) (point : Site) (free slot : Nat) (s : Bank) :=
  ((chosen x root w point.parent free point.pos (some slot.toUInt64) s).set 17 (reg point.left)).set 18 (reg point.right)

/-- The merged child also covers the old separator itself. -/
theorem inside (s : Neighbors w point c h l k r) :
    (c.wrap (point.pair l k r)).stop point.pos < (c.wrap (.one (Merge.child point l k r))).stop c.left.count := by
  have before := Prepare.upper (back:=false) (l:=l) (r:=r) (k:=k) s.pos
  change (c.wrap (point.pair l k r)).stop point.pos=c.left.prev.length+l.slots.length at before
  rw [before,(Prepare.single c _).2.2]
  simp [Merge.child,Row.part]

theorem combine (g : Layout p q v.projection) (next : Loop p pol q m x root h) (s : Neighbors w point c h l k r)
    (width : w.size < UInt64.size) (fit : f < UInt64.size) (a : l.count=4) (b : r.count=4)
    (order : Binds v.toStore lo (point.tree c l k r).slots)
    (yes : x.rank=some (lo+(c.wrap (point.pair l k r)).stop point.pos)) :
    Runs p pol q m 45 (siblings x root w point f k) (post x root w (point.tree c l k r) (h+2) lo f m) := by
  obtain ⟨_,_,_,mem,run_,u,rfl,rfl,same,done⟩ := Merge.merge (pol:=pol) (m:=m) g.merge s width fit a b
  subst mem
  let old := c.wrap (point.pair l k r)
  let t := Merge.child point l k r
  let row := c.wrap (.one t)
  have d : Prepare.Descent w u point.parent h old row point.pos c.left.count f point.right [point.right] :=
    Prepare.joined (back:=false) s done a b
  have band : Entry.Window x (lo+row.start c.left.count) (lo+row.stop c.left.count) := by
    have below := d.lower
    have low : old.start point.pos ≤ old.stop point.pos := by unfold Row.stop;omega
    have high : old.stop point.pos < row.stop c.left.count := inside s
    apply Search.known (i:=lo+old.stop point.pos) yes <;> omega
  have step := descend next s.parent s.unique width fit order d band
  have to_ : (row.child c.left.count).addr=point.left := by unfold row;rw [(Prepare.single c t).1];rfl
  rw [to_] at step
  intro frame
  refine At.call g.links.merge (g.body.site 45) (fun s => (s.set 0 u.slot).set 4 (reg point.right))
    run_ rfl (restore_pair rfl) ?_
  refine At.write (g.body.site 46) 6 point.left.toUInt64 rfl ?_
  refine At.jump (g.body.site 47) ?_
  exact At.rebase step rfl

end ViveProofs.Libraries.BTree.Pages.Delete
