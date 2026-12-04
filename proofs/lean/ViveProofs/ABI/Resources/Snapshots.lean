-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Values

/-! At the release hook, identify each cell by its original index and
the fields read by the actual loop. Stale cell contents survive
the traversal in their original positions. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources

def liveAt (s : Storage) (i : Nat) : Bool :=
  match s.phase with
  | .buffer => i < s.len
  | .compact read kept => i < kept || (read ≤ i && i < s.len)
  | .slots _ flags => 0 < s.len && i < s.capacity && flags[i]?.getD false

private theorem cursor (i kept read len : Nat) (pre : kept ≤ read) (post : read ≤ len) :
    (List.replicate kept true ++ List.replicate (read-kept) false ++ List.replicate (len-read) true)[i]?.getD false =
      (i < kept || (read ≤ i && i < len)) := by
  have sectionLen : (List.replicate kept true ++ List.replicate (read-kept) false).length = read := by simp; omega
  by_cases a : i < read
  · rw [List.getElem?_append_left (by rw [sectionLen]; exact a)]
    by_cases b : i < kept
    · simp [List.getElem?_append,b]
    · have between : i-kept < read-kept := by omega
      simp [List.getElem?_append,b,between,Nat.not_le.mpr a]
  · rw [List.getElem?_append_right (by rw [sectionLen]; omega),sectionLen]
    have high : read ≤ i := by omega
    have no : ¬i < kept := by omega
    have inside : (i-read < len-read) = (i < len) := propext (by omega)
    by_cases h : i < len <;> simp [List.getElem?_replicate,no,high,inside,h]

theorem live_mark (s : Storage) (i : Nat) (ready : s.readable extent) :
    s.mask[i]?.getD false = liveAt s i := by
  cases h : s.phase with
  | buffer => by_cases e : i < s.len <;> simp [liveAt,Storage.mask,List.getElem?_replicate,h,e]
  | compact r k =>
    simp [Storage.readable,h] at ready
    simpa [liveAt,Storage.mask,h] using cursor i k r s.len (by omega) (by omega)
  | slots =>
    by_cases empty : s.len=0
    · simp [liveAt,Storage.mask,h,empty]
    · have pos : 0<s.len := by omega
      by_cases addr : i < s.capacity <;> simp [liveAt,Storage.mask,h,empty,pos,addr,List.getElem?_take]

private theorem adjusted_read (f : α → α) (bits : List Bool) (data : List α) (i : Nat) :
    (adjusted f bits data)[i]? = if bits[i]?.getD false then data[i]?.map f else data[i]? := by
  induction bits generalizing data i with
  | nil => cases data <;> rfl
  | cons b bits ih =>
    cases data with
    | nil => simp [adjusted]
    | cons x xs =>
      cases i with
      | zero => cases b <;> rfl
      | succ i => exact ih xs i

/-- Immediately before freeing the allocation, every active child is cleared.
    Each vacant position, discarded position and spare cell retains its original value. -/
theorem snapshot_at (s : Storage) (data : List Payload) (ready : s.readable data.length) (i : Nat) :
    (s.snapshot data)[i]? = if liveAt s i then data[i]?.map Payload.cleared else data[i]? := by
  rw [Storage.snapshot,adjusted_read,live_mark s i ready]

end ViveProofs.ABI.Resources
