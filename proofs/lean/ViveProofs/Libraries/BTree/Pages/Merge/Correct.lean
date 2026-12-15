-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Merge.Rebuild
import ViveProofs.Libraries.BTree.Pages.Merge.Worker
import ViveProofs.Libraries.BTree.Pages.Find
import ViveProofs.Libraries.BTree.Pages.Chain

namespace ViveProofs.Libraries.BTree.Pages.Merge

open Vive.Core Reference IndexedSort
open Resident.Stable (Indices)

structure Merged (x : Site) (c : Window) (h : Nat) (l : Row) (k : Nat) (r : Row)
    (w u : Indices) (free : Nat) : Prop where
  parent : Block u x.parent (h+1) (c.wrap (.one (child x l k r)))
  joined : Block u x.left h (l.join k r)
  custody : Recycled w u (x.tree c l k r).pages (tree x c l k r).pages [x.right] free x.right

def answer (x : Site) (c : Window) (h : Nat) (l : Row) (k : Nat) (r : Row) (w : Indices) (free : Nat) (m : Memory) :
    Post := fun b ys after => ∃ u, b=true ∧ ys=args x u x.right ∧ after=m ∧ Merged x c h l k r w u free

/-- Any two adjacent minimum-size siblings can be merged by
    the selected worker. Its result includes the new free link
    and the unchanged sparse handles in order. -/
theorem merge (g : Layout p q) (s : Neighbors w x c h l k r) (width : w.size < UInt64.size)
    (fit : free < UInt64.size) (lc : l.count=4) (rc : r.count=4) :
    Produces p pol (Machine.frame q (args x w free)) m (answer x c h l k r w free m) := by
  refine (worker g (s.room width)).weaken ?_
  rintro _ _ _ ⟨u,rfl,rfl,rfl,done⟩
  obtain ⟨edit,link,parent,kids⟩ := rebuild s width fit lc rc done
  exact ⟨u,rfl,rfl,rfl,parent,kids,s.footprint edit,pages,
    .cons (s.right.hdr.toExtent.moved edit.toSame) link .nil⟩

end ViveProofs.Libraries.BTree.Pages.Merge
