-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.View

/-! The positions visited by each physical loop are the logical
children of the represented value. Every candidate index fits
in the corresponding allocation. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

private theorem segment (b : Bool) (xs ys : List α) (rest : List Bool) :
    marked (List.replicate xs.length b ++ rest) (xs ++ ys) =
      (if b then xs else []) ++ marked rest ys := by
  induction xs with
  | nil => cases b <;> rfl
  | cons x xs ih => cases b <;> simp [List.replicate_succ,marked,ih]

private theorem prefix_ (xs ys : List α) :
    marked (List.replicate xs.length true) (xs ++ ys) = xs := by
  have no : marked [] ys = [] := by cases ys <;> rfl
  simpa [no] using segment true xs ys []

private theorem spans (a b c d : List α) :
    marked (List.replicate a.length true ++ List.replicate b.length false ++ List.replicate c.length true)
      (a ++ b ++ c ++ d) = a ++ c := by
  simp [List.append_assoc,segment,prefix_]

theorem View.masked (view : View s data entries value) :
    marked s.mask data = entries.map Entry.item := by
  cases view with
  | vector ptr cap xs spare => simpa [Storage.mask] using prefix_ (entries.map Entry.item) spare
  | cursor ptr cap kept gap unread spare =>
    simpa [Storage.mask,Nat.add_sub_cancel_left] using spans (kept.map Entry.item) gap (unread.map Entry.item) spare
  | indexed ptr used slots =>
    have mask : (slots.map Slot.used).take slots.length = slots.map Slot.used := List.take_of_length_le (by simp)
    simp only [Storage.mask,mask]
    split
    · have e : slots.filterMap Slot.entry = [] := List.length_eq_zero_iff.mp ‹_›
      rw [e]
      cases slots <;> rfl
    · exact occupied slots

theorem View.room (view : View s data entries value) : s.mask.length ≤ data.length := by
  cases view with
  | vector | cursor => simp [Storage.mask] <;> omega
  | indexed => simp [Storage.mask]; split <;> simp

end ViveProofs.ABI.Resources
