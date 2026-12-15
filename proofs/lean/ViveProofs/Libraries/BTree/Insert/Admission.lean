-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Grow.Seed

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference
variable {v u : Arena}

/-- Orders, keys, payloads and their sparse addresses agree.
    Underlying tables may have grown. -/
structure Bindings (v u : Store) : Prop where
  projection : u.projection=v.projection
  count : u.n=v.n
  slot : u.slot=v.slot
  key : u.key=v.key
  value : u.value=v.value

theorem Bindings.refl (v : Store) : Bindings v v := ⟨rfl,rfl,rfl,rfl,rfl⟩

def Bindings.needle (g : Bindings v.toStore u.toStore) (x : Entry.Needle v) : Entry.Needle u :=
  ⟨⟨x.needle,g.projection ▸ x.ready,x.rank,fun i => by
    simpa only [Store.Tied,Store.order,g.projection,g.key,g.count] using x.exact_ i⟩,x.place,by
    simpa only [Query.Cut,Query.left,Entry.query,Query.equalLeft,Store.order,g.count,g.projection,g.key] using x.cut⟩

theorem Bindings.found (g : Bindings v.toStore u.toStore) (x : Entry.Needle v)
    (hit : Located (g.needle x) w h lo t pos) : Located x w h lo t pos := by
  cases hit with
  | hit yes => rw [g.slot];exact .hit yes
  | put no eq hole => exact .put no eq hole

inductive Admission (x : Entry.Needle v) (pol : RunPolicy) (m : Memory) : Arena → Memory → Prop where
  | spare (room : v.n<v.cells.size) : Admission x pol m v m
  | enlarged (full_ : v.n=v.cells.size) (miss : x.rank=none) (ok : Grow.possible v)
      (receipt : Grow.Receipt v pol m true (Grow.entries v ok) after) :
      Admission x pol m (Grow.install (Grow.entries v ok)) after

theorem Admission.same (g : Admission (v:=v) x pol m u after) : Bindings v.toStore u.toStore := by
  cases g with
  | spare _ => exact .refl _
  | enlarged _ _ _ _ => rw [Grow.installedStore];exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Admission.room (g : Admission x pol m u after) : u.n<u.cells.size := by
  cases g with
  | spare room => exact room
  | enlarged eq _ ok _ =>
    rw [Grow.installedStore,Grow.capacity]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) (Grow.larger _)

theorem Admission.slots (g : Admission (v:=v) x pol m u after) (old : SlotsReady v holes) : SlotsReady u holes := by
  cases g with
  | spare _ => exact old
  | enlarged _ _ ok _ => exact Grow.installedSlots (Grow.entrySlots old ok)

end ViveProofs.Libraries.BTree.Insert
