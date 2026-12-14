-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Edit.Storage

/-! Opening a cursor retains a prefix in place. Transferring a suffix
    appends its words in order to the receiver’s live prefix. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Buffer
variable {v : Buffer}
def push (v : Buffer) (x : UInt64) := {v with items := v.items.push x}
def front (v : Buffer) (n : Nat) := {v with items := (v.items.toList.take n).toArray}
def tail (v : Buffer) (n : Nat) := v.items.toList.drop n
def extend (v : Buffer) (xs : List UInt64) := {v with items := (v.items.toList ++ xs).toArray}
def erase (v : Buffer) (i : Nat) := (v.front i).extend (v.tail (i+1))

@[simp] theorem front_items (v : Buffer) (n) : (v.front n).items.toList = v.items.toList.take n := rfl
@[simp] theorem front_len (v : Buffer) (n) : (v.front n).len = min n v.len := by simp [front,len]
@[simp] theorem front_cap (v : Buffer) (n) : (v.front n).cap = v.cap := rfl
@[simp] theorem front_large (h : v.len ≤ n) : v.front n = v := by
  have e := List.take_of_length_le (l := v.items.toList) (show v.items.toList.length ≤ n from h)
  simp [front,e]
@[simp] theorem front_zero (v : Buffer) : v.front 0 = empty v.cap := by simp [front,empty]
@[simp] theorem tail_length (v : Buffer) (n) : (v.tail n).length = v.len-n := by simp [tail,len]
@[simp] theorem tail_zero (v : Buffer) : v.tail 0 = v.items.toList := by simp [tail]
theorem tail_live (h : n < v.len) : v.tail n = v.get n :: v.tail (n+1) := by
  have hit : n < v.items.size := h
  unfold tail get
  rw [List.drop_eq_getElem_cons (show n < v.items.toList.length from hit),getElem!_pos v.items _ hit]; rfl

@[simp] theorem push_len (v : Buffer) (w) : (v.push w).len = v.len+1 := Array.size_push ..
@[simp] theorem push_cap (v : Buffer) (w) : (v.push w).cap = v.cap := rfl
@[simp] theorem extend_len (v : Buffer) (xs) : (v.extend xs).len = v.len+xs.length := by simp [len,extend]
@[simp] theorem extend_cap (v : Buffer) (xs) : (v.extend xs).cap = v.cap := rfl
@[simp] theorem extend_items (v : Buffer) (xs) : (v.extend xs).items.toList = v.items.toList ++ xs := rfl
@[simp] theorem extend_push (v : Buffer) (x xs) : (v.push x).extend xs = v.extend (x::xs) := by simp [push,extend]
@[simp] theorem extend_nil (v : Buffer) : v.extend [] = v := by simp [extend]
@[simp] theorem erase_cap (v : Buffer) (i) : (v.erase i).cap = v.cap := rfl
theorem erase_len (h : i < v.len) : (v.erase i).len = v.len-1 := by simp [erase]; omega
theorem erase_items (v : Buffer) (i) :
    (v.erase i).items.toList = v.items.toList.take i ++ v.items.toList.drop (i+1) := rfl
theorem Valid.front (h : v.Valid) (i) : (v.front i).Valid :=
  ⟨by have := h.bound; simp; omega,h.fits⟩
theorem Valid.erase (h : v.Valid) (i) : (v.erase i).Valid :=
  ⟨by have := h.bound; simp [Buffer.erase]; omega,h.fits⟩
theorem Valid.extend (h : v.Valid) (xs) (spare : v.len+xs.length ≤ v.cap) : (v.extend xs).Valid :=
  ⟨by simpa using spare,h.fits⟩
end Buffer

end Vive.Core.Reference.Library.WordVector
