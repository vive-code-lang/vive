-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Image.Range

/-! Two physical runs may be moved independently when the new
    position misses the other run. Moving a run across itself
    preserves its original order. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Image.Blocks
open IndexedBuffer.Move

def single (cap a : Nat) (xs : List α) : Image α :=
  ⟨cap,xs.length,fun i => if a ≤ i then xs[i-a]? else none⟩
def pair (cap a : Nat) (xs : List α) (b : Nat) (ys : List α) : Image α :=
  ⟨cap,xs.length+ys.length,fun i => if inside a xs.length i then xs[i-a]? else (single cap b ys).cell i⟩
def separate (a m b n : Nat) := a+m ≤ b ∨ b+n ≤ a

variable {cap a b d i : Nat} {xs ys : List α}

theorem separate.reverse (s : separate a m b n) : separate b n a m := s.symm
theorem separate.out (s : separate a m b n) (h : inside a m i) : ¬inside b n i := by
  unfold separate at s; unfold inside at *; omega

theorem get (h : inside a xs.length i) : (single cap a xs).cell i = xs[i-a]? := by simp [single,h.1]
theorem missing (h : ¬inside a xs.length i) : (single cap a xs).cell i = none := by
  unfold inside at h
  change (if a ≤ i then xs[i-a]? else none) = none
  split
  · apply getElem?_neg; omega
  · rfl
theorem hit (h : inside a xs.length i) : (pair cap a xs b ys).cell i = xs[i-a]? := by simp [pair,h]
theorem other (h : ¬inside a xs.length i) : (pair cap a xs b ys).cell i = (single cap b ys).cell i := by simp [pair,h]

private theorem same {s t : Image α} (cap : s.cap = t.cap) (count : s.count = t.count) (cells : s.cell = t.cell) : s = t := by
  cases s; cases t; cases cap; cases count; cases cells; rfl

theorem flip (cap : Nat) (s : separate a xs.length b ys.length) : pair cap a xs b ys = pair cap b ys a xs := by
  have cells : (pair cap a xs b ys).cell = (pair cap b ys a xs).cell := by
    funext i
    by_cases left : inside a xs.length i
    · rw [hit left,other (s.out left),get left]
    by_cases right : inside b ys.length i
    · rw [other left,get right,hit right]
    · rw [other left,other right,missing right,missing left]
  exact same rfl (Nat.add_comm ..) cells

theorem move (src : a+xs.length ≤ cap) (dest : d+xs.length ≤ cap)
    (s : separate a xs.length b ys.length) (t : separate d xs.length b ys.length) :
    let p := pair cap a xs b ys
    p.Movable a d xs.length ∧ p.transfer a d xs.length = pair cap d xs b ys := by
  refine ⟨⟨src,dest,?_,?_⟩,?_⟩
  · intro i h
    have lt : i-a < xs.length := by unfold inside at h; omega
    rw [hit h,getElem?_pos xs _ lt]; rfl
  · intro i h g
    rw [other g,missing (t.out h)]
  · apply congrArg (Image.mk cap (xs.length+ys.length))
    funext i
    change effect (pair cap a xs b ys).cell a d xs.length i = (pair cap d xs b ys).cell i
    unfold effect
    by_cases h : inside d xs.length i
    · have before : inside a xs.length (a+(i-d)) := by unfold inside at *; omega
      rw [if_pos h,hit before,hit h,Nat.add_sub_cancel_left]
    · rw [if_neg h,other h]
      by_cases g : inside a xs.length i
      · rw [if_pos g,missing (s.out g)]
      · rw [if_neg g,other g]

theorem move_other (src : b+ys.length ≤ cap) (dest : d+ys.length ≤ cap)
    (s : separate a xs.length b ys.length) (t : separate a xs.length d ys.length) :
    let p := pair cap a xs b ys
    p.Movable b d ys.length ∧ p.transfer b d ys.length = pair cap a xs d ys := by
  rw [flip cap s,flip cap t]
  exact move src dest s.reverse t.reverse

theorem join (cap a : Nat) (xs ys : List α) :
    pair cap a xs (a+xs.length) ys = single cap a (xs++ys) := by
  have cells : (pair cap a xs (a+xs.length) ys).cell = (single cap a (xs++ys)).cell := by
    funext i
    simp only [single,pair,List.getElem?_append]
    by_cases left : a ≤ i
    · have inner : inside a xs.length i ↔ i-a < xs.length := by unfold inside; omega
      by_cases right : i-a < xs.length
      · simp [inner,left,right]
      · simp [inner,left,right,show a+xs.length ≤ i by omega,Nat.sub_sub]
    · simp [inside,left,show ¬a+xs.length ≤ i by omega]
  exact same rfl List.length_append.symm cells

end Image.Blocks

end Vive.Core.Reference.Library.WordDeque
