-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Memory
import Vive.C.Views.Admission
import Vive.Core.Reference.Library.Bytes.Model

/-! An invocation has one array per live byte allocation. Child
    descriptors retain that allocation, so edits are immediately
    visible through any other descriptor of the same element. -/
namespace ViveProofs.Renderer.Views
open Vive.C.Views
open Vive.Core.Reference.Library.Bytes (data_read)
variable {m : Heap} {v : UInt8} {p q : Location}

private theorem region (live : p.live m) (j : Nat) :
    (p.put m v)[j]! = if j = p.region then m[j]!.set! p.offset v else m[j]! := by
  by_cases eq : j = p.region
  · subst j
    simp [Location.put,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,live.1]
  · simp [Location.put,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,eq,Ne.symm eq]

theorem live_after (live : p.live m) : q.live (p.put m v) ↔ q.live m := by
  have size : (p.put m v).size = m.size := by simp [Location.put]
  unfold Location.live
  rw [size,region live]
  split
  · have width (a : ByteArray) (i b) : (a.set! i b).size = a.size := by
      change (a.data.set! i b).size = a.data.size
      simp
    rw [width]
  · rfl

private theorem same_array (a : ByteArray) (fit : i < a.size) (j : Nat) :
    (a.set! i v)[j]! = if j = i then v else a[j]! := by
  rw [data_read (a.set! i v),data_read a]
  change (a.data.set! i v)[j]! = _
  change i < a.data.size at fit
  by_cases eq : j = i
  · subst j
    simp [Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,fit]
  · simp [Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,eq,Ne.symm eq]

theorem resolves (live : p.live m) : q.load? (p.put m v) = if q = p then some v else q.load? m := by
  simp only [Location.load?,live_after live]
  by_cases inside : q.live m
  · simp only [inside,↓reduceIte,region live]
    cases p; cases q
    simp only [Location.mk.injEq]
    split
    · rename_i eq
      subst_vars
      rw [same_array _ live.2]; split <;> simp_all
    · simp_all
  · have neq : q ≠ p := fun e => inside (e ▸ live)
    simp [inside,neq]

/-- After a successful store, every load observes exactly the value
    at its allocation and offset. This covers different base offsets
    reaching the same element and disjoint slices of one array. -/
theorem load_store {a b : Descriptor} (write : a.store? m i v = some after) (j : UInt64) :
    b.load? after j = if b.at? j = a.at? i then some v else b.load? m j := by
  unfold Descriptor.store? at write
  cases loc : a.at? i with
  | none => simp [loc] at write
  | some p =>
    have done : p.live m ∧ p.put m v = after := by simpa [loc,Location.store?] using write
    rw [←done.2]
    unfold Descriptor.load?
    cases b.at? j with
    | none => rfl
    | some q => simp [resolves done.1]

theorem address {d : Descriptor} (loc : d.at? i = some p) (bases : Bases) :
    p.address bases = d.address bases + i := by
  obtain ⟨x,hit,rfl⟩ := Option.map_eq_some'.mp loc
  simp [Descriptor.address,Location.address,Location.plus,hit,UInt64.add_assoc]

end ViveProofs.Renderer.Views
