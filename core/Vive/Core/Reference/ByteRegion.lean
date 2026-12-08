-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive

/-! Immutable regions carry their contents with the view. A valid stored
    region reads and writes the corresponding external array. -/
namespace Vive.Core.Reference.ByteRegion

variable {regions : Array ByteArray} {src dst : ByteRegion}

@[simp] theorem get_stored (i : Nat) : regions[stored i]! = regions[i]! := rfl
@[simp] theorem get_immutable (bytes : Array UInt8) : regions[immutable bytes]! = ⟨bytes⟩ := rfl
@[simp] theorem get_stored? (i : Nat) : regions[stored i]? = regions[i]? := rfl
@[simp] theorem get_immutable? (bytes : Array UInt8) : regions[immutable bytes]? = some ⟨bytes⟩ := rfl

instance : LawfulGetElem (Array ByteArray) ByteRegion ByteArray valid where
  getElem?_def rs r dec := by
    cases r with
    | stored id =>
      letI : Decidable (id < rs.size) := dec
      exact getElem?_def rs id
    | immutable _ => rw [dif_pos (by trivial)]; rfl
  getElem!_def rs r := by
    cases r with
    | stored id => exact getElem!_def rs id
    | immutable _ => rfl

theorem get?_valid (r : ByteRegion) :
    regions[r]? = if r.valid regions then some regions[r]! else none := by
  by_cases ok : r.valid regions <;> simp [ok,getElem!_pos,getElem?_pos,getElem?_neg]

theorem stored_get (r : ByteRegion) (ok : r.stored?.isSome) : stored (r.stored?.get ok) = r := by
  cases r
  · rfl
  · contradiction

theorem set_readonly (readonly : ¬dst.stored?.isSome) (data : ByteArray) : dst.set regions data = regions := by
  cases dst
  · contradiction
  · rfl

@[simp] theorem set_size (r : ByteRegion) (data : ByteArray) :
    (r.set regions data).size = regions.size := by cases r <;> simp [set]

theorem valid_of_size {other : Array ByteArray} (size : regions.size = other.size) (h : valid regions src) :
    valid other src := by
  cases src
  · simpa only [valid,size] using h
  · trivial

@[simp] theorem valid_set (dst src : ByteRegion) (data : ByteArray) :
    valid (dst.set regions data) src ↔ valid regions src := by cases src <;> simp [valid]

@[simp] theorem set_set (dst : ByteRegion) (a b : ByteArray) :
    dst.set (dst.set regions a) b = dst.set regions b := by
  cases dst <;> simp [set,Array.set!_eq_setIfInBounds]

theorem set_self (ok : valid regions dst) (external : dst.stored?.isSome) (data : ByteArray) :
    (dst.set regions data)[dst]! = data := by
  cases dst with
  | immutable _ => contradiction
  | stored i =>
    change i < regions.size at ok
    rw [set,get_stored,Array.set!_eq_setIfInBounds,getElem!_pos _ _ (by simpa using ok)]
    exact Array.getElem_setIfInBounds_self _

theorem set_other (ne : src ≠ dst) (data : ByteArray) :
    (dst.set regions data)[src]! = regions[src]! := by
  cases dst <;> cases src <;> try rfl
  rename_i i j
  have diff : i ≠ j := fun eq => ne (by rw [eq])
  simp only [set,get_stored,Array.set!_eq_setIfInBounds]
  by_cases ok : j < regions.size
  · rw [getElem!_pos _ _ (by simpa using ok),getElem!_pos regions j ok]
    exact Array.getElem_setIfInBounds_ne ok diff
  rw [getElem!_neg _ _ (by simpa using ok),getElem!_neg regions j ok]

@[simp] theorem write_back (dst : ByteRegion) : dst.set regions regions[dst]! = regions := by
  cases dst with
  | immutable _ => rfl
  | stored i =>
    by_cases ok : i < regions.size <;> simp [set,Array.set!_eq_setIfInBounds,Array.setIfInBounds,getElem!_pos,ok]

/-- Consecutive updates of one region compose before a single write. -/
theorem set_update (r : ByteRegion) (data : ByteArray) (f : ByteArray → ByteArray) :
    r.set (r.set regions data) (f (r.set regions data)[r]!) = r.set regions (f data) := by
  cases r with
  | immutable _ => rfl
  | stored i =>
    by_cases inBounds : i < regions.size
    · rw [set_self (dst := stored i) inBounds rfl,set_set]
    · simp [set,Array.set!_eq_setIfInBounds,Array.setIfInBounds,inBounds]

end Vive.Core.Reference.ByteRegion
