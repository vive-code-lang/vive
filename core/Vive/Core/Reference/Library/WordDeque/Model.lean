-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType
import Vive.Core.Reference.Library.Cycle
import Vive.Core.Reference.Library.WordDeque.Image

/-! A public deque is a logical sequence, a capacity and a head.
    Its encoding places each resident in the corresponding
    circular slot and leaves every other slot vacant. -/
namespace Vive.Core.Reference.Library.WordDeque

abbrev Words := List UInt64

structure Ring (α : Type := UInt64) [Resident α] where
  cap : Nat
  head : Nat
  items : List α
  deriving Repr, DecidableEq

def headed (cap head : Nat) := head < cap ∨ (head = 0 ∧ cap = 0)

namespace Ring
variable {α : Type} [Resident α]
variable {v : Ring α}
def len (v : Ring α) := v.items.length
structure Valid (v : Ring α) : Prop where
  fits : v.cap ≤ 2^63
  head : headed v.cap v.head
  bound : v.len ≤ v.cap

theorem Valid.word (h : v.Valid) : v.cap < 2^64 := by have := h.fits; omega
theorem Valid.length (h : v.Valid) : v.len < 2^64 := Nat.lt_of_le_of_lt h.bound h.word
theorem Valid.inside (h : v.Valid) (nz : 0 < v.cap) : v.head < v.cap := by
  rcases h.head with yes | ⟨_,z⟩ <;> omega
theorem Valid.add (h : v.Valid) (index : i ≤ v.cap) : v.head+i < 2^64 := by
  have fit := h.fits
  rcases h.head with yes | ⟨a,b⟩ <;> omega

def empty (cap : Nat) : Ring := ⟨cap,0,[]⟩
theorem Valid.empty (h : n ≤ 2^63) : (Ring.empty n).Valid := by
  refine ⟨h,?_,Nat.zero_le _⟩
  by_cases z : n = 0
  · exact .inr ⟨rfl,z⟩
  · exact .inl (Nat.pos_of_ne_zero z)

def pos (v : Ring α) := Cycle.after v.cap v.head
def offset (v : Ring α) := Cycle.distance v.cap v.head
def get (v : Ring α) (i : Nat) := v.items[i]?.getD default
def image (v : Ring α) : Image α := ⟨v.cap,v.len,fun p => v.items[v.offset p]?⟩
def owner (v : Ring α) := Value.record [v.image.storage,.word v.head.toUInt64]
def view (v : Ring α) := Value.reference v.owner
def disposed (v : Ring) (m : Memory) := {m with held := m.held-v.cap}

@[simp] theorem empty_image (n : Nat) : (empty n).image = Image.empty n := by
  simp [image,empty,Image.empty,len]

theorem release (v : Ring) (m : Memory) : Reference.release v.owner m = v.disposed m := by
  simp only [owner,Reference.release,List.foldr_cons,List.foldr_nil,Image.release]; rfl

theorem Valid.position (h : v.Valid) (lt : i < v.cap) : v.pos i < v.cap := Cycle.after_lt (h.inside (by omega)) lt

theorem Valid.headed (h : v.Valid) (le : i ≤ v.cap) : WordDeque.headed v.cap (v.pos i) := by
  unfold WordDeque.headed pos Cycle.after
  rcases h.head with inside | ⟨a,b⟩ <;> split <;> omega

theorem Valid.index (h : v.Valid) (lt : i < v.cap) : v.offset (v.pos i) = i :=
  Cycle.distance_after (h.inside (by omega)) lt
theorem Valid.indexed (h : v.Valid) (lt : i < v.cap) : v.image.cell (v.pos i) = v.items[i]? := by
  simp [image,h.index lt]
theorem Valid.live (h : v.Valid) (lt : i < v.len) : v.image.cell (v.pos i) = some (v.get i) := by
  rw [h.indexed (Nat.lt_of_lt_of_le lt h.bound),get,getElem?_pos v.items _ lt]; rfl
theorem Valid.vacant (h : v.Valid) (le : v.len ≤ i) (lt : i < v.cap) : v.image.cell (v.pos i) = none := by
  rw [h.indexed lt]; exact getElem?_neg v.items _ (Nat.not_lt.mpr le)
theorem Valid.backing (h : v.Valid) (lt : i < v.len) :
    v.image.cells[v.pos i]? = some (some (Resident.value (v.get i))) := by
  rw [Image.read _ _ (h.position (Nat.lt_of_lt_of_le lt h.bound)),h.live lt]; rfl

theorem Valid.pos_zero (h : v.Valid) : v.pos 0 = v.head := by
  rcases h.head with lt | ⟨a,b⟩ <;> unfold pos Cycle.after <;> split <;> omega
end Ring

def ty := Ty.named "Deque" [.word]
structure Request (α : Type := UInt64) [Resident α] where
  deq : Ring α
  valid : deq.Valid
  a : UInt64
  b : UInt64
  policy : RunPolicy
  mem : Memory

end Vive.Core.Reference.Library.WordDeque
