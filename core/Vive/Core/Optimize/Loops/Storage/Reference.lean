-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Storage.Invariant
import Vive.Core.Reference.Primitive.Eval

namespace Vive.Core.Loops.Storage.Directory

/-- The free-list word of a vacant slot is hidden in the directory projection. -/
def project (heads : Nat) (words : Array UInt64) (cells : Array (Option α)) : Table :=
  let word := fun i => (words[i]?.getD 0).toNat
  let dir := (List.range heads).map (fun i => some (word i))
  let links := (List.range cells.size).map (fun i => cells[i]?.join.map fun _ => word (heads+i))
  ⟨heads, dir ++ links⟩

theorem projected_cell (heads : Nat) (words : Array UInt64) (cells : Array (Option α)) (i : Nat) :
    (project heads words cells).present i = cells[i]?.join.isSome := by
  unfold project Table.present
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left,List.getElem?_map]
  by_cases hi : i < cells.size
  · rw [List.getElem?_range hi]
    cases h : cells[i]? with
    | none => simp [h]
    | some a => cases a <;> simp [h]
  · rw [List.getElem?_eq_none_iff.mpr (by simp; omega), Array.getElem?_eq_none_iff.mpr (by omega)]
    rfl

inductive Source (heads : Nat) (cells : Array (Option α)) : Nat → Prop where
  | head (inside : i < heads) : Source heads cells i
  | next (live : cells[i]?.join = some v) : Source heads cells (heads+i)

theorem masked_head (hash mask : UInt64) (cells : Array (Option α)) :
    Source (mask.toNat + 1) cells ((hash &&& mask).toNat) := by
  apply Source.head
  rw [UInt64.toNat_and]
  exact Nat.lt_succ_of_le (Nat.and_le_right ..)

theorem cursor_address (mask index : UInt64) (inside : index.toNat < cap)
    (geometry : mask.toNat + 1 + cap ≤ UInt64.size) :
    (mask + 1 + index).toNat = mask.toNat + 1 + index.toNat := by
  have first : mask.toNat + 1 < UInt64.size := by omega
  have last : mask.toNat + 1 + index.toNat < UInt64.size := by omega
  simp [UInt64.toNat_add,Nat.mod_eq_of_lt first,Nat.mod_eq_of_lt last]

theorem Source.fits {words : Array UInt64} (h : Source heads cells p) (geometry : heads + cells.size ≤ words.size) :
    p < words.size := by
  cases h with
  | head inside => omega
  | next live =>
    rename_i i v
    have hi : i < cells.size := by
      by_cases fit : i < cells.size
      · exact fit
      · rw [Array.getElem?_eq_none_iff.mpr (by omega)] at live
        cases live
    omega

theorem Source.read {words : Array UInt64} (h : Source heads cells p) (read : words[p]? = some value) :
    (project heads words cells).edges[p]? = some (some value.toNat) := by
  cases h with
  | head inside =>
    unfold project
    rw [List.getElem?_append_left (by simpa using inside),List.getElem?_map,List.getElem?_range inside]
    simp [read]
  | next live =>
    rename_i i v
    have hi : i < cells.size := by
      by_cases fit : i < cells.size
      · exact fit
      · rw [Array.getElem?_eq_none_iff.mpr (by omega)] at live
        cases live
    unfold project
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_range hi,Option.map_some]
    change some (cells[i]?.join.map (fun _ => (words[heads+i]?.getD 0).toNat)) = _
    rw [live,read]
    rfl

theorem read_exact {words : Array UInt64} (hit : words[offset.toNat]? = some value)
    (input : Reference.readArg frame index = .ok offset)
    (storage : Reference.liveAt frame slot = .ok (.reference (.owner ownerId words))) :
    Reference.runOp policy frame mem (.load dst slot index) =
      .ok ⟨true, frame.set! dst (some (.word value)), mem⟩ := by
  obtain ⟨room,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  have view : words.toSubarray[offset.toNat]? = some words[offset.toNat] := by
    have bound : offset.toNat < words.toSubarray.size := by simpa [Array.toSubarray,Subarray.size] using room
    rw [getElem?_pos words.toSubarray _ bound]
    change some (words.toSubarray.get ⟨_,bound⟩) = _
    simp [Subarray.get,Array.toSubarray]
  simp [Reference.runOp,Reference.readWords,storage,input,view,pure,bind,Except.pure,Except.bind]

/-- A directory head or live-cell successor addresses the actual borrowed word owner. -/
theorem read_word {ownerId : Nat} {words : Array UInt64} {cells : Array (Option Reference.Value)}
    (accessible : Source heads cells offset.toNat) (fits : heads + cells.size ≤ words.size)
    (input : Reference.readArg frame index = .ok offset)
    (storage : Reference.liveAt frame slot = .ok (.reference (.owner ownerId words))) :
    ∃ w, Reference.runOp policy frame mem (.load dst slot index) =
      .ok ⟨true, frame.set! dst (some (.word w)), mem⟩ := by
  exact ⟨_,read_exact (Array.getElem?_eq_getElem (accessible.fits fits)) input storage⟩

/-- A reachable nonzero link authorizes the actual checked sparse borrow.
Its successful frame installs the reference and retains the backing memory. -/
theorem borrow {words : Array UInt64} {cells : Array (Option Reference.Value)}
    (valid : Valid (project heads words cells)) (fromSource : Source heads cells source)
    (read : words[source]? = some link) (nonzero : 0 < link.toNat)
    (input : Reference.readArg frame index = .ok (link-1))
    (store : Reference.liveAt frame src = .ok (.reference (.indexed count cells))) :
    ∃ value, cells[link.toNat-1]?.join = some value ∧
      Reference.runOp policy frame memory (.borrowCell dst src index) =
        .ok ⟨true, frame.set! dst (some (.reference value)), memory⟩ := by
  have present := target_present valid (fromSource.read read) nonzero
  rw [projected_cell] at present
  obtain ⟨v, live⟩ := Option.isSome_iff_exists.mp present
  refine ⟨v,live,?_⟩
  have one : (1 : UInt64) ≤ link := UInt64.le_iff_toNat_le.mpr (by simpa using nonzero)
  have cell : cells[link.toNat-1]?.bind id = some v := live
  simp [Reference.runOp, input,store,UInt64.toNat_sub_of_le _ _ one,cell,pure,bind,Except.bind,Except.pure]

end Vive.Core.Loops.Storage.Directory
