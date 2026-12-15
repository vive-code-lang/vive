-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Leaf.Code
import ViveProofs.Libraries.BTree.Insert.Selection

namespace ViveProofs.Libraries.BTree.Insert.Leaf

open Vive.Core Reference
open Resident.Stable (Indices)
variable {v u : Arena} {x : Entry.Needle v} {w : Indices}

structure Plan (v : Arena) (a i : Nat) (key : Value) (j : Nat) : Prop where
  slots : ∃ holes, SlotsReady v holes
  path : ∃ t h s, Stock v t h s ∧ Hole v.nodes a i (h+1) t j
  room : v.n<v.cells.size
  cut : Cut v.toStore key j

theorem plan (g : Entry.RankKey.Layout p q v.projection) (old : Available v)
    (site : Selection x pol m u (some (.leaf a i)) after) : Plan u a i x.needle x.place := by
  obtain ⟨same,ready⟩ := site.ready old
  obtain ⟨miss,room,path⟩ := site.leaf
  exact ⟨ready.slots,path,room,same.cut (Insert.cut g x miss pol m)⟩

namespace Plan

variable {key : Value} (plan : Plan v a i key j)
include plan

theorem space : Space v := by
  obtain ⟨_,ok⟩ := plan.slots
  exact (supply ok plan.room).toSpace

theorem bound : Pages.Extent v.nodes a ∧ i ≤ v.nodes.map a ∧ v.nodes.map a < 9 := by
  obtain ⟨_,_,_,_,hole⟩ := plan.path
  exact hole.room

theorem save (change : Filled v.nodes w a i (pick v)) (width : w.size<UInt64.size) :
    Inserted v (updated v w width key val j plan.cut plan.space) a i key val j := by
  obtain ⟨_,ok⟩ := plan.slots
  obtain ⟨t,h,free,stock,hole⟩ := plan.path
  obtain ⟨z,edit⟩ := hole.insert (outside:=[]) change stock.pool
  have fresh := supply ok plan.room
  exact ⟨plan.cut,plan.space,rfl,change,⟨_,Leaf.slots ok fresh plan.cut⟩,.inr ⟨z,h,free,edit.stock stock plan.cut plan.space⟩⟩

end Plan
end ViveProofs.Libraries.BTree.Insert.Leaf
