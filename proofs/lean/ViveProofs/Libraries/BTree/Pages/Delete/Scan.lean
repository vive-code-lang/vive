-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Delete.Code

namespace ViveProofs.Libraries.BTree.Pages.Delete

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena} {x : Entry.Needle v} {w : Indices} {r : Row}
  {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def test (hit : Option UInt64) := if hit.isSome then 15 else 7
def leaf (hit : Option UInt64) := if hit.isSome then 18 else 10
def branch (hit : Option UInt64) := if hit.isSome then 22 else 11

theorem scan (g : Layout p q v.projection) (width : w.size < UInt64.size) (b : Block w a h r)
    (order : Binds v.toStore lo r.slots) (window : Entry.Window x lo (lo+r.slots.length))
    (next : ∀ i hit, Search.Choice x lo r i hit → Runs p pol q m (test hit) (chosen x root w a f i hit) P) :
    Runs p pol q m 4 (pending x root w a f pos) P := by
  obtain ⟨_,i,hit,ran,found⟩ := Search.scan (pol:=pol) (m:=m) g.scan width b order window pos
  intro frame
  refine At.clear (g.body.site 4) 8 rfl ?_
  refine At.borrow (g.body.site 5) (.owner w.id_ w.table) rfl ?_
  refine At.call g.links.scan (g.body.site 6) (fun s => (s.set 7 (reg i)).set 8 (hit.map Value.word))
    ran rfl (restore_pair rfl) ?_
  cases hit <;>
    refine At.clear (g.body.site _) 28 rfl ?_ <;>
    exact At.rebase (next i _ found) rfl

theorem marker (g : Layout p q v.projection) (width : w.size < UInt64.size) (b : Block w a h r)
    (stop : h=0 → Runs p pol q m (leaf hit) (chosen x root w a f i hit) P)
    (more : h≠0 → Runs p pol q m (branch hit) (chosen x root w a f i hit) P) :
    Runs p pol q m (test hit) (chosen x root w a f i hit) P := by
  have := b.hdr.size
  have yes (z : w.map (a+10)=0) : h=0 := by by_cases eq : h=0;exact eq;exact (b.edge eq z).elim
  have no (live : w.map (a+10)≠0) : h≠0 := fun off => live (b.hdr.marker off)
  intro s
  cases hit <;>
    refine At.bin (g.body.site _) (add a 10) rfl ?_ <;>
    refine Indices.load (g.body.site _) w (i:=a+10) rfl rfl (by omega) (by omega) ?_ <;>
    exact Resident.testEq (g.body.site _) (j:=0) rfl rfl (w.sized _) (by decide)
      (fun z => At.rebase (stop (yes z)) rfl) (fun on => At.rebase (more (no on)) rfl)

end ViveProofs.Libraries.BTree.Pages.Delete
