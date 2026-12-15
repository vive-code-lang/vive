-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Step.Path

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort Traversal

abbrev slice (v : Arena) (i : Nat) := Range.Interval.mk i v.n

/-- The merge walks each input once, using only the front stack.
    Residents before the cut have left their original slots. -/
structure Side (v : Arena) (i : Nat) where
  tape : Tape
  cells : Array (Option Value)
  ready : (Into.zone v false).Ready tape i
  items : Into.Residents v.toStore (slice v i) cells
  same : v.links.Same tape.path

namespace Side

variable {v : Arena}

def cursor (s : Side v i) := Into.Cursor.mk s.tape.path s.tape.used (Into.split v) s.cells
def image (s : Side v i) := Into.value v s.cursor (slice v i)
def fields (s : Side v i) := Into.Step.fields v s.cursor (slice v i)

theorem consuming (s : Side v i) : Into.Consuming v s.cursor (slice v i) :=
  ⟨s.items,s.same,fun b => by
    cases b
    · exact .warm s.ready
    · exact .cold rfl⟩

def next (s : Side v i) (live : i < v.n) (t : Tape) (pos : (Into.zone v false).Ready t (i+1))
    (changed : (Into.zone v false).Changed s.tape t) : Side v (i+1) :=
  ⟨t,s.cells.set! (v.slot i) none,pos,by
    have h := s.items.take live false
    simpa [Range.Interval.next,Range.Interval.rank,Range.Interval.live,slice,live] using h,s.same.trans changed.toSame⟩

theorem start (g : Spine.Layout p q) (valid : Into.Fits v z) :
    ∃ cost, ∃ out : Side v 0, out.cells = v.cells ∧
      Returns p pol cost (Machine.frame q #[ref v.table,v.links.slot,reg 0,reg v.root,reg 0]) m true
        #[ref v.table,out.tape.path.slot,reg out.tape.used,reg v.root,reg 0] m := by
  let d := Into.zone v false
  let t := Tape.mk v.links 0
  have zero : d.Ready t (d.rest 0 v.n) := ⟨valid.path,(Into.zone_cap v false).2,.empty (Into.zone_cap v false).1⟩
  have tree : Tree d.v v.root 0 v.n z ∨ (v.root = 0 ∧ 0=v.n) := from_root valid.tree
  have room : 0 < v.n → d.space t z := fun live => valid.room live false
  obtain ⟨cost,tape,ran,ready,changed⟩ := Spine.worker (pol:=pol) (m:=m) g d t tree zero room
  exact ⟨cost,⟨tape,v.cells,ready,.initial _,changed.toSame⟩,rfl,ran⟩

end Side

end ViveProofs.Libraries.BTree.Append
