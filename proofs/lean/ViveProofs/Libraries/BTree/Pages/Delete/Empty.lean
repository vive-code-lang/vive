-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Delete.Worker
import ViveProofs.Libraries.BTree.Pages.Shrink.Worker

namespace ViveProofs.Libraries.BTree.Pages.Delete

open Vive.Core Reference Library IndexedSort
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem noPage (g : Entry.Scan.Layout p q v.projection) (x : Entry.Needle v) (zero : v.nodes.size=0) :
    ∃ cost, Returns p pol cost (Machine.frame q (Entry.Scan.args x v.root 1 none)) m false
      (Entry.Scan.args x v.root 1 none) m := by
  apply Produces.returns
  refine Produces.start g.body (n:=15) (s:=Entry.Scan.base x v.root 1 none Bank.empty) ?_ rfl
  refine At.write (g.body.site 0) 6 1 rfl ?_
  refine v.eof (g.body.site 1) (k:=v.root.toUInt64) zero rfl rfl ?_
  exact At.finish (g.body.site 8) (Entry.Scan.args x v.root 1 none) rfl ⟨rfl,rfl,rfl⟩

/-- A map with no node allocation takes the load-failure edges
    of scan, delete and shrink. It returns the original arenas. -/
theorem empty (g : Layout p q v.projection) (x : Entry.Needle v) (zero : v.nodes.size=0) :
    ∃ cost, Returns p pol cost (Machine.frame q (args x)) m false (args x) m := by
  obtain ⟨_,ran⟩ := noPage (pol:=pol) (m:=m) g.scan x zero
  apply Produces.returns
  refine start g ?_
  intro s
  refine At.clear (g.body.site 4) 8 rfl ?_
  refine At.borrow (g.body.site 5) v.table rfl ?_
  refine At.call g.links.scan (g.body.site 6) id ran rfl (restore_keep rfl) ?_
  refine At.clear (g.body.site 49) 28 rfl ?_
  refine At.bin (g.body.site 7) (add v.root 10) rfl ?_
  refine v.eof (g.body.site 8) (k:=(v.root+10).toUInt64) zero rfl rfl ?_
  exact At.finish (g.body.site 10) (args x) rfl ⟨rfl,rfl,rfl⟩

theorem noRoot (g : Shrink.Layout q) (zero : v.nodes.size=0) :
    ∃ cost, Returns p pol cost (Machine.frame q (Shrink.args v.nodes v.root free)) m false
      (Shrink.args v.nodes v.root free) m := by
  apply Produces.returns
  let base := ((Bank.empty.set 0 v.nodes.slot).set 1 (reg v.root)).set 2 (reg free)
  refine Produces.start g.down (n:=6) (s:=base) ?_ rfl
  refine v.eof (g.down.site 0) (k:=v.root.toUInt64) zero rfl rfl ?_
  exact At.finish (g.down.site 9) (Shrink.args v.nodes v.root free) rfl ⟨rfl,rfl,rfl⟩

end ViveProofs.Libraries.BTree.Pages.Delete
