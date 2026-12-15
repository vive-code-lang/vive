-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Pop
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree.Repack

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

/-- Before its left child is entered, a pending separator is nine
    words before the edge. The child holds the traversal state. -/
structure Deferred (w : Indices) (sep child n h next : Nat) : Prop where
  first : sep ≠ 0
  later : sep+9 < child
  end_ : child+3 ≤ w.size
  edge : w.map (sep+9) = child
  count : w.map child = n
  unit : w.map (child+1) = 10^h
  parent : w.map (child+2) = next

theorem resume (g : Layout q) (x : Source) (live : i < x.data.n) (d : Deferred w sep child n h next)
    (fits : w.size < UInt64.size)
    (done : Runs p pol q m P 11 (x.active (w.write sep (x.data.slot i)) top i next child n h)) :
    Runs p pol q m P 26 (x.pending w top (i+1) sep) := by
  intro s
  let b := x.pending w top (i+1) sep s
  let out := w.write sep (x.data.slot i)
  have pos := d.first
  have later := d.later
  have high := d.end_
  have size : out.size = w.size := Indices.size_write
  refine testZero (g.down.site 26) (show sep < UInt64.size by omega) rfl (by omega) ?_
  intro _
  refine At.rebase (patch:=fun _ => Pop.before x i b) (fun _ => ?_) rfl
  refine Pop.worker g true x b live ?_
  refine Indices.store (i:=sep) (j:=x.data.slot i) (g.down.site 34) w rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.down.site 35) (add sep 9) rfl ?_
  refine Indices.load (i:=sep+9) (g.down.site 36) out rfl rfl (by omega) (by omega) ?_
  rw [show out.map (sep+9) = child from (w.kept (by omega)).trans d.edge]
  refine Indices.load (i:=child) (g.down.site 37) out rfl rfl (by omega) (by omega) ?_
  rw [show out.map child = n from (w.kept (by omega)).trans d.count]
  refine At.bin (g.down.site 38) (inc child) rfl ?_
  refine Indices.load (i:=child+1) (g.down.site 39) out rfl rfl (by omega) (by omega) ?_
  rw [show out.map (child+1) = 10^h from (w.kept (by omega)).trans d.unit]
  refine At.bin (g.down.site 40) (add child 2) rfl ?_
  refine Indices.load (i:=child+2) (g.down.site 41) out rfl rfl (by omega) (by omega) ?_
  rw [show out.map (child+2) = next from (w.kept (by omega)).trans d.parent]
  refine At.jump (g.down.site 42) ?_
  exact At.rebase done rfl

end ViveProofs.Libraries.BTree.Repack
