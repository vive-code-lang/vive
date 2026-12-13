-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Index

/-! A wrapped ring has a high run starting at the head, a low run
    starting at zero and a vacant middle. A contiguous ring places
    all of its residents at or above the head. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Ring
variable {v : Ring α}
def high (v : Ring α) := v.cap-v.head
def low (v : Ring α) := v.len-v.high
def wraps (v : Ring α) := v.high < v.len
instance (v : Ring α) : Decidable v.wraps := inferInstanceAs (Decidable (_ < _))

theorem Valid.head_le (h : v.Valid) : v.head ≤ v.cap := by rcases h.head with ok | ⟨_,_⟩ <;> omega
theorem Valid.low_le (h : v.Valid) : v.low ≤ v.head := by
  have bound := h.bound
  unfold low high; omega
theorem Valid.head_high (h : v.Valid) : v.head+v.high = v.cap := Nat.add_sub_of_le h.head_le
theorem beyond (h : v.len ≤ i) : v.items[i]? = none := getElem?_neg _ _ (Nat.not_lt.mpr h)

theorem above (v : Ring α) (h : v.head ≤ i) : v.image.cell i = v.items[i-v.head]? := by
  simp [image,offset,Cycle.distance,h]
theorem Valid.below (h : v.Valid) (lt : i < v.head) : v.image.cell i = v.items[v.high+i]? := by
  have bound := h.head_le
  have e : v.cap+i-v.head=v.high+i := by unfold high; omega
  simp [image,offset,Cycle.distance,Nat.not_le.mpr lt,e]

theorem Valid.low_read (h : v.Valid) (lt : i < v.low) : v.image.cell i = some (v.get (v.high+i)) := by
  rw [h.below (Nat.lt_of_lt_of_le lt h.low_le)]
  apply get_eq; unfold low at lt; omega

theorem Valid.vacancy (h : v.Valid) (le : v.low ≤ i) (lt : i < v.head) : v.image.cell i = none := by
  rw [h.below lt]; apply beyond; unfold low at le; omega

theorem high_read (v : Ring α) (enough : v.high ≤ v.len) (ge : v.head ≤ i) (lt : i < v.cap) :
    v.image.cell i = some (v.get (i-v.head)) := by
  rw [v.above ge]; apply get_eq; unfold high at enough; omega

def relocate (v : Ring α) (size head : Nat) := {v with cap := size,head}
@[simp] theorem relocate_cap (v : Ring α) (n a) : (v.relocate n a).cap = n := rfl
@[simp] theorem relocate_head (v : Ring α) (n a) : (v.relocate n a).head = a := rfl
@[simp] theorem relocate_len (v : Ring α) (n a) : (v.relocate n a).len = v.len := rfl
@[simp] theorem relocate_items (v : Ring α) (n a) : (v.relocate n a).items = v.items := rfl
theorem Valid.relocated (h : v.Valid) (bound : v.cap ≤ n) (fit : n ≤ 2^63) (valid : WordDeque.headed n a) :
    (v.relocate n a).Valid := ⟨fit,valid,Nat.le_trans h.bound bound⟩

def dest (v : Ring α) (n : Nat) := v.head+(n-v.cap)
theorem Valid.dest_high (h : v.Valid) (more : v.cap ≤ n) : v.dest n+v.high = n := by
  have := h.head_high
  unfold dest; omega
theorem Valid.rest (h : v.Valid) (more : v.cap ≤ n) : (v.relocate n (v.dest n)).high = v.high := by
  have := h.dest_high more
  change n-v.dest n = _; omega

structure Growth (v : Ring α) (size : Nat) : Prop where
  valid : v.Valid
  more : v.cap < size
  fits : size ≤ 2^63

theorem Growth.kept (h : v.Growth n) : (v.relocate n v.head).Valid :=
  h.valid.relocated (Nat.le_of_lt h.more) h.fits (.inl (Nat.lt_of_le_of_lt h.valid.head_le h.more))
theorem Growth.raised (h : v.Growth n) (wrapped : v.wraps) : (v.relocate n (v.dest n)).Valid := by
  have cap := h.valid.bound
  have ge := h.more
  unfold wraps at wrapped
  have pos := h.valid.inside (by omega)
  apply h.valid.relocated (Nat.le_of_lt ge) h.fits
  left; unfold dest; omega
end Ring

end Vive.Core.Reference.Library.WordDeque
