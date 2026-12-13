-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Layout
import Vive.Core.Reference.Library.WordDeque.Image.Range
import Vive.Core.Reference.Library.WordDeque.Image.Growth

/-! When the extension can hold the low run, place it immediately
    after the high run. The head stays in place and the logical
    sequence becomes contiguous in the enlarged ring. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Ring
open IndexedBuffer
variable {v : Ring α}

def extra (v : Ring α) (n : Nat) := n-v.cap
def enlarged (v : Ring α) (n : Nat) := v.image.extend n
def lower (v : Ring α) (n : Nat) := (v.enlarged n).transfer 0 v.cap v.low
def higher (v : Ring α) (n : Nat) := (v.enlarged n).transfer v.head (v.dest n) v.high

theorem below_cap (h : i < v.cap) : (v.enlarged size).cell i = v.image.cell i := if_pos h
theorem past_cap (h : v.cap ≤ i) : (v.enlarged size).cell i = none := if_neg (Nat.not_lt.mpr h)

theorem Growth.low_move (h : v.Growth n) (fit : v.low ≤ v.extra n) :
    (v.enlarged n).Movable 0 v.cap v.low := by
  have wide := h.more
  have first := h.valid.low_le
  have head_ := h.valid.head_le
  unfold extra at fit
  refine ⟨by change 0+v.low ≤ n; omega,by change v.cap+v.low ≤ n; omega,?_,?_⟩
  · intro i h_
    have lt : i < v.low := by unfold Move.inside at h_; omega
    rw [below_cap (by omega),h.valid.low_read lt]; rfl
  · intro i h_ _; exact past_cap h_.1

private theorem before (h : v.Growth n) (fit : v.low ≤ v.extra n) (left : i < v.head) :
    (v.relocate n v.head).image.cell i = none := by
  rw [h.kept.below left]; apply beyond
  have ge := h.more
  have := h.valid.head_le
  unfold low high extra at fit
  change v.len ≤ n-v.head+i; omega

private theorem orig (h : v.head ≤ i) :
    (v.relocate n v.head).image.cell i = v.items[i-v.head]? := (v.relocate n v.head).above h

theorem Growth.low_result (h : v.Growth n) (fit : v.low ≤ v.extra n) :
    (v.lower n).storage = (v.relocate n v.head).image.storage := by
  have first := h.valid.low_le
  have last_ := h.valid.head_le
  have width := h.valid.head_high
  apply Image.congr_storage
  · rfl
  · rfl
  intro i _
  change Move.effect (v.enlarged n).cell 0 v.cap v.low i = _
  unfold Move.effect
  by_cases dst : Move.inside v.cap v.low i
  · rw [if_pos dst,Nat.zero_add]
    obtain ⟨start,stop⟩ := dst
    have b : i-v.cap < v.head := by omega
    rw [below_cap (by omega),h.valid.below b,orig (by omega),show v.high+(i-v.cap) = i-v.head by omega]
  rw [if_neg dst]
  by_cases src : Move.inside 0 v.low i
  · rw [if_pos src,before h fit (by unfold Move.inside at src; omega)]
  rw [if_neg src]
  unfold Move.inside at dst src
  by_cases pre : i < v.head
  · rw [below_cap (by omega),h.valid.vacancy (by omega) pre,before h fit pre]
  rw [orig (by omega)]
  by_cases hi : i < v.cap
  · rw [below_cap hi,v.above (by omega)]
  · rw [past_cap (by omega),beyond (by unfold low at dst; omega)]

theorem Growth.linear (h : v.Growth n) (nowrap : ¬v.wraps) :
    (v.enlarged n).storage = (v.relocate n v.head).image.storage := by
  have zero : v.low = 0 := by unfold wraps low at *; omega
  rw [←h.low_result (by rw [zero]; exact Nat.zero_le _)]
  apply Image.congr_storage
  · rfl
  · rfl
  intro i _
  change _ = Move.effect (v.enlarged n).cell 0 v.cap v.low i
  simp only [zero,Move.zero]
end Ring

end Vive.Core.Reference.Library.WordDeque
