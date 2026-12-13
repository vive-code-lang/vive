-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.Low

/-! Moving the high run toward the new end shifts the head by
    the extension size. The destination can overlap the source;
    the low run stays at the beginning of the allocation. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Ring
open IndexedBuffer
variable {v : Ring α}

theorem Growth.high_move (h : v.Growth n) (wrap : v.wraps) :
    (v.enlarged n).Movable v.head (v.dest n) v.high := by
  have span := h.valid.head_high
  have bound := h.more
  have end_ := h.valid.dest_high (Nat.le_of_lt bound)
  refine ⟨by change v.head+v.high ≤ n; omega,by change v.dest n+v.high ≤ n; omega,?_,?_⟩
  · rintro i ⟨start,stop⟩
    rw [below_cap (by omega),high_read v (Nat.le_of_lt wrap) start (by omega)]; rfl
  · rintro i ⟨start,_⟩ no
    apply past_cap
    unfold Move.inside at no
    unfold dest at start; omega

theorem Growth.high_result (h : v.Growth n) (wrap : v.wraps) :
    (v.higher n).storage = (v.relocate n (v.dest n)).image.storage := by
  have len := h.valid.bound
  have width := h.valid.head_high
  have cap := Nat.le_of_lt h.more
  have end_ := h.valid.dest_high cap
  have higher : v.head ≤ v.dest n := by unfold dest; omega
  let new := v.relocate n (v.dest n)
  have valid := h.raised wrap
  apply Image.congr_storage
  · rfl
  · rfl
  intro i lt
  change i < n at lt
  change Move.effect (v.enlarged n).cell v.head (v.dest n) v.high i = new.image.cell i
  unfold Move.effect
  by_cases used : v.dest n ≤ i
  · have src : v.head+(i-v.dest n) < v.cap := by omega
    have dst : Move.inside (v.dest n) v.high i := ⟨used,by omega⟩
    rw [if_pos dst,below_cap src,v.above (by omega),new.above used]
    change v.items[v.head+(i-v.dest n)-v.head]? = v.items[i-v.dest n]?
    rw [show v.head+(i-v.dest n)-v.head = i-v.dest n by omega]
  have before : i < new.head := Nat.lt_of_not_ge used
  have miss : ¬ Move.inside (v.dest n) v.high i := by unfold Move.inside; omega
  rw [if_neg miss,valid.below before,h.valid.rest cap]
  by_cases low : i < v.head
  · have below : ¬Move.inside v.head v.high i := by unfold Move.inside; omega
    rw [if_neg below,below_cap (by omega),h.valid.below low]; rfl
  have out : new.len ≤ v.high+i := by change v.len ≤ _; omega
  rw [beyond out]
  split
  · rfl
  · rename_i far
    apply past_cap
    unfold Move.inside at far; omega
end Ring

end Vive.Core.Reference.Library.WordDeque
