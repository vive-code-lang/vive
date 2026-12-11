-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrameProof
import Vive.Core.Optimize.SlotRestore.Projection

namespace Vive.Core.SlotRestore
open Fields Analysis

private abbrev write (fs : List Nat) (i : Nat) (m : Positions) :=
  (fs.zipIdx i).foldl (fun acc (slot,j) => acc.insert slot j) m

private theorem away (unused : x ∉ fs) (i : Nat) (m : Positions) :
    (write fs i m)[x]? = m[x]? := by
  induction fs generalizing i m with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.mem_cons,not_or] at unused
    change (write rest (i+1) (m.insert y i))[x]? = _
    rw [ih unused.2,Std.HashMap.getElem?_insert]
    simp [Ne.symm unused.1]

private theorem at_last (hit : ListCounts.Last fs x j) : (last fs)[x]? = some j := by
  have at_ (i : Nat) (m : Positions) : (write fs i m)[x]? = some (i+j) := by
    induction fs generalizing i j m with
    | nil => simp [ListCounts.Last] at hit
    | cons y rest ih =>
      change (write rest (i+1) (m.insert y i))[x]? = _
      cases j with
      | zero =>
        cases Option.some.inj hit.1
        rw [away (show x ∉ rest from hit.2)]
        simp
      | succ j =>
        rw [show i+(j+1)=i+1+j by omega]
        exact ih hit _ _
  simpa only [Nat.zero_add] using at_ 0 (.emptyWithCapacity fs.length)

private theorem covers (fs : List Nat) (x : Nat) : (last fs).contains x = fs.contains x := by
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  by_cases h : x ∈ fs
  · obtain ⟨j,found⟩ := ListCounts.Last.exists_of_mem h
    simp [at_last found, h]
  · have no : (last fs)[x]? = none := by
      simpa using away h 0 (.emptyWithCapacity fs.length)
    simp [no,h]

private theorem final_write (pos : fs[j]? = some x) :
    (last fs)[x]? = some j ↔ x ∉ fs.drop (j+1) := by
  refine ⟨fun hit => ?_,fun h => at_last ⟨pos,h⟩⟩
  obtain ⟨k,final_⟩ := ListCounts.Last.exists_of_mem (List.mem_of_getElem? pos)
  cases Option.some.inj ((at_last final_).symm.trans hit)
  exact final_.2

private theorem pack_eq (dst : Nat) (fs : List Nat) (h : Holder) :
    packed dst ok (Indexed.firstPositions fs id) h = h.payload? (.pack dst fs) ok := by
  have present : (fs.findIdx? (· == h.slot)).isSome = fs.contains h.slot := by
    rw [List.findIdx?_isSome]
    apply Bool.eq_iff_iff.mpr
    simp
  change _ = if !(dst::fs).contains h.slot then some h else if ok then h.relocated? (.pack dst fs) else none
  rw [List.contains_cons,←present]
  unfold packed
  rw [Indexed.firstPositions_eq]
  cases loc : fs.findIdx? (· == h.slot) <;> simp [Holder.relocated?,loc]

private theorem unpack_eq (src : Nat) (fs : List Nat) (h : Holder) :
    unpacked src ok (last fs) fs.toArray h = h.payload? (.unpack src fs) ok := by
  change _ = if !(src::fs).contains h.slot then some h else if ok then h.relocated? (.unpack src fs) else none
  by_cases same : h.slot = src
  · subst src
    cases ok <;> simp [unpacked,Holder.relocated?,guard]
    cases h.fields <;> simp
    next j rest =>
      cases hit : fs[j]? <;> simp [hit]
      next dst => simp [final_write hit]
  · simp [unpacked,Holder.relocated?,guard,failure,covers,same,Ne.symm same]

private theorem known_writes (known : Range.writtenSlots ok op = some writes) :
    ScalarInputs.written ok op = some writes := by
  unfold ScalarInputs.written
  split <;> first | exact known | contradiction

theorem project_eq (op : Op) (ok : Bool) (origins : Array (Option Holder)) :
    project op ok origins = origins.map (fun place => place.bind (·.payload? op ok)) := by
  unfold project
  split
  · split <;> first | rfl | rw [funext (pack_eq _ _)]
  · split <;> first | rfl | rw [funext (unpack_eq _ _)]
  · rfl
  · have saved (writes : List Nat) (known : Range.writtenSlots ok op = some writes) :
        (fun place : Option Holder => place.bind (·.payload? op ok)) =
          fun place => place.filter fun h => !writes.contains h.slot := by
      funext place
      cases place with
      | none => rfl
      | some h =>
        simp [Option.filter,Holder.payload?,Holder.after?,Holder.relocated?,
          CallFrame.keeps_empty,ScalarInputs.clobbers,known_writes known, *]
    split
    · rw [saved [] (by assumption)]
      ext i <;> simp [Option.filter]
      split <;> simp_all
    · rw [saved _ (by assumption)]
      rfl
    · rfl

end Vive.Core.SlotRestore
