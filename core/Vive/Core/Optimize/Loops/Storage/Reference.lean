-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Storage.Invariant
import Vive.Core.Reference.Primitive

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
