-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Values
import Vive.Core.Reference.Destruction.Inventory

/-! Physical reservations and the logical values they retain. A cursor
may have arbitrary stale cells between its kept prefix and unread
suffix. Sparse slots may have arbitrary bytes in each vacant cell. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

structure Entry where
  ty : Shape
  item : Payload
  value : Value

inductive Slot where
  | hole (stale : Payload)
  | live (elem : Entry)

def Slot.entry : Slot → Option Entry
  | .hole _ => none
  | .live e => some e

def Slot.item : Slot → Payload
  | .hole p => p
  | .live e => e.item

def Slot.value (s : Slot) := s.entry.map Entry.value
def Slot.used (s : Slot) := s.entry.isSome

inductive View : Storage → List Payload → List Entry → Value → Prop where
  | vector (ptr : Option Nat) (cap : Nat) (xs : List Entry) (spare : List Payload) :
    View ⟨ptr,cap,xs.length,.buffer⟩ (xs.map Entry.item ++ spare) xs (.buffer cap (xs.map Entry.value).toArray)
  | cursor (ptr : Option Nat) (cap : Nat) (kept : List Entry) (gap : List Payload) (unread : List Entry)
      (spare : List Payload) :
    View ⟨ptr,cap,kept.length+gap.length+unread.length,.compact (kept.length+gap.length) kept.length⟩
      (kept.map Entry.item ++ gap ++ unread.map Entry.item ++ spare) (kept ++ unread)
      (.compact cap ⟨(kept.map Entry.value).toArray,gap.length,unread.map Entry.value⟩)
  | indexed (ptr used : Option Nat) (xs : List Slot) :
    View ⟨ptr,xs.length,(xs.filterMap Slot.entry).length,.slots used (xs.map Slot.used)⟩
      (xs.map Slot.item) (xs.filterMap Slot.entry)
      (.indexed (xs.filterMap Slot.entry).length (xs.map Slot.value).toArray)

theorem occupied (xs : List Slot) :
    marked (xs.map Slot.used) (xs.map Slot.item) = (xs.filterMap Slot.entry).map Entry.item := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [marked,Slot.item,Slot.used,Slot.entry,ih]

private theorem interval (a b c d : List α) :
    (a ++ b ++ c ++ d).take a.length ++ ((a ++ b ++ c ++ d).take (a.length+b.length+c.length)).drop (a.length+b.length) =
      a ++ c := by
  have first : (a ++ b ++ c ++ d).take a.length = a := by simp [List.append_assoc]
  have second : (a ++ b ++ c ++ d).take (a.length+b.length+c.length) = a ++ b ++ c := by
    exact List.take_left' (by simp [Nat.add_assoc])
  rw [first,second,←List.length_append]
  simp

theorem View.selected (v : View s data xs value) : s.select data = xs.map Entry.item := by
  cases v with
  | vector => simp [Storage.select]
  | cursor ptr cap kept gap unread spare =>
    simpa [Storage.select] using interval (kept.map Entry.item) gap (unread.map Entry.item) spare
  | indexed ptr used slots =>
    have taken : (slots.map Slot.item).take slots.length = slots.map Slot.item := List.take_of_length_le (by simp)
    simp only [Storage.select,taken,occupied]
    split <;> simp_all

theorem View.children (v : View s data xs value) :
    Vive.Core.Reference.Destruction.children value = xs.map Entry.value := by
  cases v with
  | vector => simp [Vive.Core.Reference.Destruction.children]
  | cursor => simp [Vive.Core.Reference.Destruction.children,Vive.Core.Compaction.contents]
  | indexed ptr used slots =>
    simp only [Vive.Core.Reference.Destruction.children,List.toList_toArray]
    induction slots with
    | nil => rfl
    | cons s xs ih => cases s <;> simp [Slot.value,Slot.entry,ih]

theorem View.capacity (v : View s data xs value) :
    Vive.Core.Reference.Destruction.localInventory value = { capacity := s.capacity } := by
  cases v <;> simp [Vive.Core.Reference.Destruction.localInventory]

end ViveProofs.ABI.Resources
