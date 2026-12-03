-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Lanes.Bits

/-! Shifting a packed big-endian stream by whole octets places
    the original suffix at its front. The highest octet is exactly
    the quotient after removing the lower seven octets. -/
namespace Vive.Core.Reference.Library.Bytes.Lanes

open Endian (bits)
def forward (w : UInt64) (n : Nat) := w <<< (bits n).toUInt64

private theorem count (h : k<64) : (k.toUInt64.toBitVec % 64).toNat = k := by
  rw [BitVec.toNat_umod]
  change k.toUInt64.toNat % 64 = k
  rw [UInt64.toNat_ofNat_of_lt' (show k<2^64 by omega),Nat.mod_eq_of_lt h]

theorem up (w : UInt64) (h : i<8) (lt : k<8) :
    lane (forward w k) i = if k≤i then lane w (i-k) else 0 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j small
  change bit (lane (forward w k) i) j = bit _ j
  rw [lane_bit _ h small]
  have x : 8*i+j<64 := by omega
  simp only [forward,UInt64.toBitVec_shiftLeft,BitVec.shiftLeft_eq',BitVec.getLsbD_shiftLeft,
    count (Endian.count lt),x,decide_true,Bool.true_and]
  by_cases yes : k≤i
  · rw [if_pos yes,lane_bit _ (by omega) small]
    have pos : ¬8*i+j<bits k := by unfold bits; omega
    have at_ : 8*i+j-bits k=8*(i-k)+j := by unfold bits; omega
    simp [pos,at_]
  · rw [if_neg yes]
    have pos : 8*i+j<bits k := by unfold bits; omega
    simp [pos,bit]

theorem next (w : UInt64) (h : k+i<8) : bytes (forward w k) i = bytes w (k+i) := by
  change lane (forward w k) (7-i) = lane w (7-(k+i))
  rw [up w (by omega) (by omega),if_pos (by omega),show 7-i-k=7-(k+i) by omega]

theorem top (x : UInt64) : (lane x 7).toNat = x.toNat / 2^56 := by
  change x.toNat / 2^56 % 256 = _
  have := x.toNat_lt
  omega
theorem first (x : UInt64) : x >>> 56 = (bytes x 0).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt8.toNat_toUInt64]
  change (x >>> (56:Nat).toUInt64).toNat = (lane x 7).toNat
  rw [Endian.shifting (by decide),top]

end Vive.Core.Reference.Library.Bytes.Lanes
