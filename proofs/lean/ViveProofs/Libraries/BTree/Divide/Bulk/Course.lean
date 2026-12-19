-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Bulk.Build

namespace ViveProofs.Libraries.BTree.Divide.Bulk

open Vive.Core Reference Library IndexedSort Traversal
open Resident.Stable (Indices)
variable {v small : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def waiting (x : Entry.Needle v) (small : Arena) (t : Tape) (links : Indices) (s : Bank) :=
  let b := frame x {old v with links:=links} {old small with nodes:=t.path} s
  (((b.set 6 (reg x.place)).set 7 (reg t.used)).set 11 none).set 14 none

private def follow (x : Entry.Needle v) (small : Arena) (t : Tape) (links : Indices) (s : Bank) :=
  (waiting x small t links s).set 11 (reg (head x false))

private def mark (t : Tape) (links : Indices) (j index : Nat) (s : Bank) :=
  (((s.set 33 t.path.slot).set 7 (reg t.used)).set 44 links.slot).set j (reg index)

private theorem second (g : Layout p q) (x : Entry.Needle v) (buf : Buffer (moving x) small)
    (slots : Insert.SlotsReady v old_) (reserve : 20*(v.cells.size/4+3)≤v.nodes.size)
    (ready : (region v small.nodes.size).Ready t (side x true).start) (same : small.nodes.Same t.path)
    (before : (side x false).Edits v.links w x.place) :
    Runs p pol q m (post x small m) 11 (follow x small t w) := by
  have room : v.cells.size≤w.size := by rw [before.size];exact slots.links
  obtain ⟨_,_,_,mem,ran,out,z,rfl,rfl,eq,_,keep,after⟩ :=
    Chain.worker (pol:=pol) (m:=m) g.order (side x true) room ready
  subst mem
  have next := build (pol:=pol) (m:=m) g x buf slots reserve (linked x before after) (same.trans keep)
  intro s
  refine At.borrow (g.body.site 11) v.table rfl ?_
  refine At.bin (g.body.site 12) (IndexedSort.subtract x.cut.1) rfl ?_
  refine At.call g.chain (g.body.site 13) (mark out z 14 (head x true)) ran rfl (restore_four rfl) ?_
  refine At.clear (g.body.site 67) 12 rfl ?_
  exact At.rebase next rfl

theorem course (g : Layout p q) (x : Entry.Needle v) (buf : Buffer (moving x) small)
    (slots : Insert.SlotsReady v old_) (reserve : 20*(v.cells.size/4+3)≤v.nodes.size)
    (ready : (region v small.nodes.size).Ready t 0) (same : small.nodes.Same t.path) :
    Runs p pol q m (post x small m) 9 (waiting x small t v.links) := by
  obtain ⟨_,_,_,mem,ran,out,z,rfl,rfl,eq,mid,keep,after⟩ :=
    Chain.worker (pol:=pol) (m:=m) g.order (side x false) slots.links ready
  subst mem
  change (region v small.nodes.size).Ready out (0+x.place) at mid
  rw [Nat.zero_add] at mid
  have next := second (pol:=pol) (m:=m) g x buf slots reserve mid (same.trans keep) after
  intro s
  refine At.borrow (g.body.site 9) v.table rfl ?_
  refine At.call g.chain (g.body.site 10) (mark out z 11 (head x false)) ran rfl (restore_four rfl) ?_
  refine At.clear (g.body.site 65) 10 rfl ?_
  exact At.rebase next rfl

end ViveProofs.Libraries.BTree.Divide.Bulk
