-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Blend.Wire
import Vive.Core.IndexedBuffer

namespace Vive.Core.Reference.Library.PackedKey.Key
open Bytes.Lanes

def setWord (k : Key) (slot : Nat) (w : UInt64) : Key :=
  ⟨⟨k.data.id,k.data.cells.set! slot w,by simpa using k.data.fits⟩,k.size⟩
def blend (k : Key) (slot start count : Nat) (wire : UInt64) : Key :=
  k.setWord slot (Blend.replace k.data.cells[slot]! wire start count)

@[simp] theorem capacity (k : Key) : (k.blend s a n w).data.cells.size=k.data.cells.size := by
  simp [blend,setWord]
@[simp] theorem length (k : Key) : (k.blend s a n w).size=k.size := rfl
@[simp] theorem identity (k : Key) : (k.blend s a n w).data.id=k.data.id := rfl

theorem placed (k : Key) (ok : slot<k.data.cells.size) :
    (k.setWord slot w).octet i=if i/8=slot then bytes w (i%8) else k.octet i := by
  simp only [octet,setWord,getElem!_def,Array.set!_eq_setIfInBounds]
  by_cases h : i/8=slot
  · rw [if_pos h,h,Array.getElem?_setIfInBounds_self_of_lt ok]
  · rw [if_neg h,Array.getElem?_setIfInBounds_ne (Ne.symm h)]

theorem updated (k : Key) (ok : slot<k.data.cells.size) (nz : 0<n) (fit : a+n≤8) :
    (k.blend slot a n w).octet i =
    if 8*slot+a≤i ∧ i<8*slot+a+n then bytes w (i-(8*slot+a)) else k.octet i := by
  rw [blend,placed k ok]
  by_cases at_ : i/8=slot
  · rw [if_pos at_,Blend.laneAt _ _ nz fit (show i%8<8 by omega)]
    by_cases inside : 8*slot+a≤i ∧ i<8*slot+a+n
    · rw [if_pos (by omega),if_pos inside,show i%8-a=i-(8*slot+a) by omega]
    · rw [if_neg (by omega),if_neg inside,octet,at_]
  · rw [if_neg at_,if_neg (by omega)]
end Vive.Core.Reference.Library.PackedKey.Key
