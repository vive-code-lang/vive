-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Representation
import Vive.Core.Reference.Destruction.Inventory

/-! Relate the typed physical owners to the exact inventory in
the Reference destruction theorem. The resulting equation preserves
every other memory component and both existing receipt prefixes. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

open Vive.Core.Reference

def inventory (xs : Trace) : Destruction.Inventory :=
  { owners := xs.filterMap (·.id), capacity := (xs.map Release.capacity).sum }

theorem inventory_append (xs ys : Trace) : inventory (xs ++ ys) = (inventory xs).followedBy (inventory ys) := by
  have add (a b : List Nat) : (a ++ b).sum = a.sum+b.sum := by induction a <;> simp_all [Nat.add_assoc]
  simp [inventory,Destruction.Inventory.followedBy,add]

private def item (e : Entry) := (e.value,inventory e.item.trace)

private theorem collected (xs : List Entry) :
    Destruction.collect (xs.map item) {} = inventory (collect (xs.map Entry.item)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Destruction.collect (xs.map item) {}).followedBy (inventory x.item.trace) =
      inventory (collect (xs.map Entry.item) ++ x.item.trace)
    rw [ih,inventory_append]

private theorem compound (xs : List Entry)
    (each : ∀ x ∈ xs, Destruction.Holds x.value (inventory x.item.trace)) :
    Destruction.Holds (.record (xs.map Entry.value)) (inventory (Payload.pack (xs.map Entry.item)).trace) := by
  rw [Payload.pack_trace,←collected]
  refine .node _ (xs.map item) ?_ ?_
  · simp [Destruction.children,item,Function.comp_def]
  · intro e hit
    obtain ⟨x,member,rfl⟩ := List.mem_map.mp hit
    exact each x member

private theorem reservation (view : View d data xs v)
    (each : ∀ x ∈ xs, Destruction.Holds x.value (inventory x.item.trace)) :
    Destruction.Holds v (inventory (Payload.storage d (.ofList data)).trace) := by
  have grouped (entries : List Entry) :
      Destruction.collect (entries.map item) {capacity := d.capacity} =
        inventory (collect (entries.map Entry.item) ++ [d.released data]) := by
    induction entries with
    | nil => simp [collect,join,Destruction.collect,inventory,Release.capacity,Release.id,Storage.released,Storage.allocation]
    | cons h hs ih =>
      change (Destruction.collect (hs.map item) _).followedBy (inventory h.item.trace) =
        inventory ((collect (hs.map Entry.item) ++ h.item.trace) ++ [d.released data])
      rw [ih,inventory_append,inventory_append,inventory_append]
      simp [Destruction.Inventory.followedBy,inventory,Release.id,Release.capacity,Storage.released,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [Payload.storage_trace,view.selected,←grouped,←view.capacity]
  refine .node _ (xs.map item) ?_ ?_
  · simp [view.children,item,Function.comp_def]
  · intro e hit
    obtain ⟨x,member,rfl⟩ := List.mem_map.mp hit
    exact each x member

private theorem tagged_ (n : UInt64) (xs : List Entry)
    (each : ∀ x ∈ xs, Destruction.Holds x.value (inventory x.item.trace)) :
    Destruction.Holds (.record (.word n :: xs.map Entry.value)) (inventory (collect (xs.map Entry.item))) := by
  let head := Entry.mk .word (.word n) (.word n)
  have tag : Destruction.Holds head.value (inventory head.item.trace) := .node _ [] rfl (by simp)
  have fields := compound (head :: xs) (List.forall_mem_cons.mpr ⟨tag,each⟩)
  simpa [head,Payload.trace,Payloads.ofList_traces,collect,join] using fields

theorem RepresentsIn.inventory (h : RepresentsIn family depth t x v) : Destruction.Holds v (inventory x.trace) := by
  induction h with
  | link _ _ ih => exact ih
  | @atom v _ _ data ok =>
    cases v <;> first | exact .node _ [] rfl (by simp) | contradiction
  | word => exact .node _ [] rfl (by simp)
  | @owner level id xs _ =>
    have leaf := Destruction.Holds.node (.owner id xs) [] rfl (by simp)
    simpa [Payload.trace,ViveProofs.ABI.Resources.inventory,Destruction.collect,
      Destruction.localInventory,Release.id,Release.capacity] using leaf
  | fixed xs _ ih | product xs _ ih | array xs _ _ ih => exact compound xs ih
  | arrayPrefix _ _ _ ih => exact ih
  | tagged before after_ xs _ _ ih =>
    simpa [Payload.trace,Payloads.ofList_traces,collect] using tagged_ before.length.toUInt64 xs ih
  | absent _ tag _ _ null_ =>
    simpa [Payload.trace,null_,collect,join] using tagged_ (1-tag).toUInt64 [] (by simp)
  | present path tag xs live _ ih =>
    simpa [Payload.trace,live,Payloads.ofList_traces,collect] using tagged_ tag.toUInt64 xs ih
  | @cell n t x v _ _ ptr _ ih =>
    let inv := ViveProofs.ABI.Resources.inventory x.trace
    have one := Destruction.Holds.node (.buffer 1 #[v]) [(v,inv)] rfl (by simpa using ih)
    rw [Payload.trace,inventory_append]
    simpa [Destruction.localInventory,Destruction.collect,Destruction.Inventory.followedBy,inv,
      ViveProofs.ABI.Resources.inventory,Release.capacity,Release.id,Nat.add_comm] using one
  | store d data xs v view _ _ _ ih => exact reservation view ih

theorem Represents.inventory (h : Represents t x v) : Destruction.Holds v (ViveProofs.ABI.Resources.inventory x.trace) :=
  RepresentsIn.inventory h

theorem RepresentsIn.releases (h : RepresentsIn family depth t x v) (m : Vive.Core.Reference.Memory) :
    Vive.Core.Reference.release v m = (ViveProofs.ABI.Resources.inventory x.trace).apply m :=
  Destruction.release_inventory h.inventory m

theorem Represents.releases (h : Represents t x v) (m : Vive.Core.Reference.Memory) :
    Vive.Core.Reference.release v m = (ViveProofs.ABI.Resources.inventory x.trace).apply m :=
  RepresentsIn.releases h m

end ViveProofs.ABI.Resources
