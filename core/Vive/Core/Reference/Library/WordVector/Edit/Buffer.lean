-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Storage

/-! The exact array effects of replacement, swapping and popping.
    Swap-removal moves the final word into the selected position
    and preserves every other word of the surviving prefix. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Buffer
variable {v : Buffer}

def last (v : Buffer) := v.len-1
def get (v : Buffer) (i : Nat) := v.items[i]!
def back (v : Buffer) := v.get v.last
def replace (v : Buffer) (i : Nat) (w : UInt64) := {v with items := v.items.set! i w}
def swap (v : Buffer) (i j : Nat) :=
  {v with items := (IndexedBuffer.swap v.items i j).getD v.items}
def pop (v : Buffer) := {v with items := v.items.pop}
def swapRemove (v : Buffer) (i : Nat) := (v.swap i v.last).pop

@[simp] theorem replace_cap (v : Buffer) (i w) : (v.replace i w).cap = v.cap := rfl
@[simp] theorem replace_len (v : Buffer) (i w) : (v.replace i w).len = v.len := by
  simp [replace,len,Array.set!_eq_setIfInBounds]
theorem replaced (hit : i < v.len) (j w) :
    (v.replace i w).items[j]? = if i = j then some w else v.items[j]? := by
  simp [replace,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,show i < v.items.size from hit]

@[simp] theorem swap_cap (v : Buffer) (i j) : (v.swap i j).cap = v.cap := rfl
@[simp] theorem swap_len (v : Buffer) (i j) : (v.swap i j).len = v.len := by
  unfold swap IndexedBuffer.swap len
  split
  · split <;> simp
  · simp
theorem swap_live (hi : i < v.len) (hj : j < v.len) :
    (v.swap i j).items = v.items.swap i j hi hj := by
  simp [swap,IndexedBuffer.swap,show i < v.items.size from hi,show j < v.items.size from hj]

theorem swapped (hi : i < v.len) (hj : j < v.len) (lt : k < v.len) :
    (v.swap i j).get k = if k = i then v.get j else if k = j then v.get i else v.get k := by
  rw [get,swap_live hi hj]
  have a : i < v.items.size := hi
  have b : j < v.items.size := hj
  have c : k < v.items.size := lt
  have d : k < (v.items.swap i j a b).size := by simpa
  simp only [get,getElem!_pos v.items i a,getElem!_pos v.items j b,getElem!_pos v.items k c,getElem!_pos (v.items.swap i j a b) k d,Array.getElem_swap]

@[simp] theorem pop_cap (v : Buffer) : v.pop.cap = v.cap := rfl
@[simp] theorem pop_len (v : Buffer) : v.pop.len = v.len-1 := Array.size_pop
theorem popped (lt : i < v.len-1) : v.pop.get i = v.get i := by
  have a : i < v.items.pop.size := by simpa [len] using lt
  have b : i < v.items.size := by simp at a; omega
  simp only [get,pop,getElem!_pos v.items.pop i a,getElem!_pos v.items i b,Array.getElem_pop]

theorem last_lt (h : v.len ≠ 0) : v.last < v.len := by unfold last; omega

theorem back_of_swap (h : i < v.len) : (v.swap i v.last).back = v.get i := by
  have last := last_lt (show v.len ≠ 0 by omega)
  have same : (v.swap i v.last).last = v.last := by simp [Buffer.last]
  rw [back,same,swapped h last last]
  split <;> simp_all

theorem removed (hi : i < v.len) (lt : j < v.len-1) :
    (v.swapRemove i).get j = if j = i then v.back else v.get j := by
  have last := last_lt (show v.len ≠ 0 by omega)
  have edge : j ≠ v.last := by unfold Buffer.last; omega
  rw [swapRemove,popped (by simpa using lt),swapped hi last (by omega),if_neg edge]
  rfl

theorem Valid.pop (vld : v.Valid) : v.pop.Valid := ⟨by simp; have := vld.bound; omega,vld.fits⟩
theorem Valid.swap (vld : v.Valid) (i j : Nat) : (v.swap i j).Valid := ⟨by simpa using vld.bound,vld.fits⟩
theorem Valid.replace (vld : v.Valid) (i : Nat) (w : UInt64) : (v.replace i w).Valid := ⟨by simpa using vld.bound,vld.fits⟩
end Buffer

end Vive.Core.Reference.Library.WordVector
