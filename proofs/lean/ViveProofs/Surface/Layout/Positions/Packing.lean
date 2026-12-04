-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Positions.Segments
import Vive.Surface.Aggregate

/-! The emitted vector contains the tag, the complete payload and
    a zero in every padding word. Selecting a field recovers its part. -/
namespace ViveProofs.Surface.Layout.Positions
open Vive.Surface Vive.Surface.Layout

open Lowering (Value)
open Lowering.Aggregate (taggedWords)

private theorem largest_mem (as : List Arm) (base : Nat) :
    let total := as.foldl (fun n a => max n a.width) base
    base ≤ total ∧ ∀ a ∈ as, a.width ≤ total := by
  induction as generalizing base with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨bound,tail⟩ := ih (max base a.width)
    exact ⟨Nat.le_trans (Nat.le_max_left ..) bound,
      List.forall_mem_cons.mpr ⟨Nat.le_trans (Nat.le_max_right ..) bound,tail⟩⟩

theorem arm_fits (h : Representation.Certified e) (kind : e.isOutcome t) (arm : a ∈ arms e t) :
    1 + a.width ≤ e.width t := by
  rw [tagged_width h kind,←Array.foldl_toList]
  exact Nat.add_le_add_left ((largest_mem _ 0).2 _ (Array.mem_toList.mpr arm)) 1

theorem operands (xs : Array String) (k) (live : 0 < xs.size) : (Value.ofOperands xs k).operands = xs := by
  apply Array.toList_inj.mp
  unfold Value.operands Value.ofOperands
  simp only [Array.toList_append,Array.toList_extract,←Array.getElem?_toList]
  change [xs.toList[0]?.getD ""] ++ xs.toList.extract 1 xs.toList.length = xs.toList
  cases eq : xs.toList with
  | nil =>
    change 0 < xs.toList.length at live
    simp [eq] at live
  | cons h t => simp [List.extract]

theorem tagged_list (w n src) : (taggedWords w n src).toList = toString n :: src.toList ++ List.replicate (w-1-src.size) "0" := by
  simp [taggedWords]

theorem tagged_size {xs : Array String} (limit : 1+xs.size ≤ width) : (taggedWords width n xs).size = width := by
  simp [taggedWords]
  omega

theorem payload_size {v : String × Array Ty} {chunks : List (List String)} (h : Segments e (numbered v.2).toList chunks) :
    chunks.flatten.length = (branch e i v).width := by
  rw [h.width,←product_spec,numbered_width]
  rfl

structure Encoding (e : TypeEnv) (ty : Ty) (arm : Arm) (chunks : List (List String)) (vector : Array String) : Prop where
  size : vector.size = e.width ty
  tag : vector[0]? = some (toString arm.ordinal)
  payload : (vector.extract 1 (1+arm.width)).toList = chunks.flatten
  padding : (vector.extract (1+arm.width) vector.size).toList = List.replicate (e.width ty-1-arm.width) "0"
  selects : ∀ i : Nat, ∀ f, arm.fields[i]? = some f → ∃ part, chunks[i]? = some part ∧ (f.select vector).toList = part

theorem encoding (h : Representation.Certified e) (kind : e.isOutcome ty)
    {ordinal : Nat} (chosen : (e.alternatives ty)[ordinal]? = some v)
    (chunks : Segments e (numbered v.2).toList vals) :
    Encoding e ty (branch e ordinal v) vals (taggedWords (e.width ty) ordinal vals.flatten.toArray) := by
  let arm := branch e ordinal v
  let words := taggedWords (e.width ty) ordinal vals.flatten.toArray
  let fill := List.replicate (e.width ty-1-arm.width) "0"
  have loc : (arms e ty)[ordinal]? = some arm := by rw [arm_at,chosen];rfl
  have budget := arm_fits h kind (Array.mem_of_getElem? loc)
  have len : vals.flatten.length = arm.width := payload_size chunks
  have body : words.toList = (toString ordinal :: vals.flatten) ++ fill := by
    simp only [words,tagged_list,List.toList_toArray,List.size_toArray,len,fill]
  have capacity : words.size = e.width ty := tagged_size (by simpa [len] using budget)
  change Encoding e ty arm vals words
  refine ⟨capacity,?_,?_,?_,?_⟩
  · rw [←Array.getElem?_toList,body];rfl
  · rw [Array.toList_extract,body,←len]
    simp [List.extract,Nat.add_sub_cancel_left,-List.length_flatten]
  · rw [Array.toList_extract,body,capacity,←len]
    simp [List.extract,fill,←len,Nat.sub_sub,Nat.add_comm]
  intro i f has
  obtain ⟨part,loc,get⟩ := chunks.variant has (toString ordinal) fill
  rw [←body] at get
  exact ⟨part,loc,get⟩

end ViveProofs.Surface.Layout.Positions
