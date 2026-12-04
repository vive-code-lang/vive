-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Payload

/-! Accumulating a scalar from the last continuation back to
    its header yields the same word as forward decoding. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

namespace Payload
def add (a x : UInt64) (i : Nat) := a ||| (x <<< i.toUInt64)
def reverse (f : Octets) : Nat → UInt64 → Nat → UInt64
  | 0,a,i => add a (first (f 0)) i
  | k+1,a,i => reverse f k (add a (tail (f (k+1))) i) (i+6)
private theorem shuffle (a x y : UInt64) (h : i+6<64) :
    add (add a y i) x (i+6)=add a (join 6 x y) i := by
  have lt : (6:UInt64).toNat+i.toUInt64.toNat<64 := by
    rw [UInt64.toNat_ofNat_of_lt' (show i<2^64 by omega)]; change 6+i<64; omega
  have step : (i+6).toUInt64=(6:UInt64)+i.toUInt64 := by rw [Nat.add_comm]; exact UInt64.ofNat_add _ _
  unfold add join
  rw [step,UInt64.shiftLeft_add_of_toNat_lt lt,UInt64.shiftLeft_or,UInt64.or_assoc,UInt64.or_comm (y <<< _)]; rfl
theorem reverses (f : Octets) (a : UInt64) (h : i+6*k<64) :
    reverse f k a i=add a (forward f k) i := by
  induction k generalizing a i with
  | zero => rfl
  | succ k ih =>
    rw [reverse,ih _ (by omega),joined,append,shuffle _ _ _ (by omega)]
theorem back {f : Octets} (h : Scalar f n) : (reverse f (size f-1) 0 0).toNat=codePoint f := by
  rw [reverses _ _ (by have := length f; omega)]
  simpa [add] using decoded h
end Payload

end Vive.Core.Reference.Library.UTF8.Characters
