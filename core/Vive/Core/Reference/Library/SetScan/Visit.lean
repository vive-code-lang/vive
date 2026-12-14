-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetScan.Model
import Vive.Core.Reference.Library.Adapter.Visit

/-! An owning cursor visits the same positions as a borrowed scan.
    A visit holds the resident and a hole in its original slot. -/
namespace Vive.Core.Reference.Library.SetScan
def Table.cursor (t : Table) (at_ : UInt64) := Value.record [t.owner,.word at_]
def Table.taken (t : Table) (i : Nat) := Value.indexed (t.count-1) (t.backing.set! i none)
def Table.vacated (t : Table) (i : Nat) : Value :=
  let s := Value.record [t.taken i,t.dir,.word t.mask,.word t.top.toUInt64,.word t.free]
  .record [s,.word (i+1).toUInt64]
def Table.visit (t : Table) (i : Nat) (key : Value) :=
  Value.record [t.vacated i,.word i.toUInt64,key]

def Request.visit (x : Request) : Adapter.Visit :=
  let v := match x.hit.2 with
    | some k => x.t.visit (x.stop-1) k
    | none => x.t.cursor x.stop.toUInt64
  ⟨x.t.cursor x.start,x.hit.2.isSome,v,x.mem,x.policy,x.hit.1⟩

theorem found (xs : List (Option α)) (h : (first xs).2=some v) :
    0<(first xs).1 ∧ xs[(first xs).1-1]?=some (some v) := by
  induction xs with
  | nil => contradiction
  | cons k xs ih =>
    cases k with
    | some w => cases h;exact ⟨by simp [first],rfl⟩
    | none =>
      obtain ⟨pos,slot⟩ := ih h
      change 0<(first xs).1+1 ∧ (none::xs)[(first xs).1+1-1]?=_
      rw [show (first xs).1+1-1=((first xs).1-1)+1 by omega]
      exact ⟨by omega,slot⟩
theorem Request.occupied (x : Request) (h : x.hit.2=some v) :
    0<x.stop ∧ x.t.slots[x.stop-1]?=some (some v) := by
  obtain ⟨pos,slot⟩ := found x.rest h
  change 0<x.hit.1 at pos
  change (x.t.slots.drop x.at_)[x.hit.1-1]?=_ at slot
  rw [List.getElem?_drop] at slot
  unfold stop; rw [show x.at_+x.hit.1-1=x.at_+(x.hit.1-1) by omega]
  exact ⟨by omega,slot⟩

theorem Table.restore (t : Table) (h : t.slots[i]?=some (some v)) :
    (t.backing.set! i none)[i]?=some none ∧
    Value.indexed (t.count-1+1) ((t.backing.set! i none).set! i (some v))=t.storage := by
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  have data : t.backing[i]?=some (some v) := by
    rw [backing,List.getElem?_toArray,List.getElem?_append_left lt,h]
  obtain ⟨inside,key⟩ := Array.getElem?_eq_some_iff.mp data
  have live : v∈t.slots.filterMap id := List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? h,rfl⟩
  have pos : 0<t.count := List.length_pos_of_mem live
  constructor
  · simp [Array.set!_eq_setIfInBounds,inside]
  · rw [show t.count-1+1=t.count by omega,storage]
    congr 1
    apply Array.ext
    · simp [Array.set!_eq_setIfInBounds]
    · intro j _ hj
      by_cases eq : i=j
      · subst j;simp [Array.set!_eq_setIfInBounds,key,inside]
      · simp [Array.set!_eq_setIfInBounds,Array.getElem_setIfInBounds hj,eq,Ne.symm eq]
end Vive.Core.Reference.Library.SetScan
