-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Image.Blocks
import Vive.Core.Reference.Library.WordDeque.Layout

/-! A wrapped ring contains a prefix at its high addresses and a
    suffix at zero. A linear ring places both in order above its head. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Contiguous
open Image.Blocks

def front (v : Ring α) := v.items.take v.high
def back (v : Ring α) := v.items.drop v.high
def free (v : Ring α) := v.cap-v.len
def parts (v : Ring α) (a b : Nat) := pair v.cap a (front v) b (back v)
def linear (v : Ring α) (d : Nat) := single v.cap d v.items
def reversed (v : Ring α) (d : Nat) := single v.cap d (back v ++ front v)

variable {v : Ring α} {a b d : Nat}

@[simp] theorem splice (v : Ring α) : front v ++ back v = v.items := List.take_append_drop ..
theorem front_size (h : v.wraps) : (front v).length = v.high := by
  simp [front,Nat.min_eq_left (show v.high ≤ v.items.length from Nat.le_of_lt h)]
@[simp] theorem back_size (v : Ring α) : (back v).length = v.low := List.length_drop ..
@[simp] theorem total (v : Ring α) : (back v ++ front v).length = v.len := by
  rw [List.length_append,Nat.add_comm,←List.length_append,splice]; rfl

theorem initial (h : v.Valid) (wraps : v.wraps) : v.image.storage = (parts v v.head 0).storage := by
  apply Image.congr_storage
  · rfl
  · change v.items.length = (front v).length+(back v).length
    rw [←List.length_append,splice]
  · intro i lt
    change i < v.cap at lt
    unfold parts
    by_cases head : v.head ≤ i
    · have end_ := h.head_high
      have yes : IndexedBuffer.Move.inside v.head (front v).length i := by
        rw [front_size wraps]; unfold IndexedBuffer.Move.inside; omega
      rw [hit yes,v.above head]; simp [front,show i-v.head < v.high by omega]
    · rw [other (fun t => head t.1),h.below (Nat.lt_of_not_ge head)]
      simp [single,back]

theorem straight (h : v.Valid) (here : headed v.cap d) (le : d+v.len ≤ v.cap) :
    (v.relocate v.cap d).image.storage = (linear v d).storage := by
  have valid := h.relocated (Nat.le_refl _) h.fits here
  apply Image.congr_storage
  · rfl
  · rfl
  · intro i _
    by_cases before : d ≤ i
    · rw [(v.relocate v.cap d).above before]; simp [linear,single,before]
    · rw [valid.below (Nat.lt_of_not_ge before)]
      change v.items[v.cap-d+i]? = _
      rw [Ring.beyond (by omega)]
      simp [linear,single,before]

theorem ordered (wraps : v.wraps) : parts v d (d+v.high) = linear v d := by
  unfold parts linear
  rw [←front_size wraps,join,splice]

theorem backward (v : Ring α) (d) : parts v (d+v.low) d = reversed v d := by
  unfold parts reversed
  rw [←back_size,Image.Blocks.flip _ (.inr (Nat.le_refl _)),join]

structure Space (v : Ring α) : Prop where
  valid : v.Valid
  wraps : v.wraps
  active : 0 < v.len
  width : v.high+v.low = v.len
  start : free v+v.low = v.head
  finish : v.head+v.high = v.cap

theorem space (h : v.Valid) (wraps : v.wraps) : Space v := by
  have wrap : v.high < v.len := wraps
  have end_ := h.head_high
  have size := h.bound
  exact ⟨h,wraps,by omega,by unfold Ring.low; omega,by unfold free Ring.low; omega,end_⟩

end Contiguous

end Vive.Core.Reference.Library.WordDeque
