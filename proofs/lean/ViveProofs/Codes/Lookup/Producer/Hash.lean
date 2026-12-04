-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Entry

/-! The generator and checked query choose the identical bucket.
    Its index fits the allocated array for every spelling. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)

theorem count_pos (n : Nat) : 0 < Packing.count n := by
  unfold Packing.count
  split
  · decide
  · exact Nat.pow_pos (by decide)

theorem index_eq (xs : Array UInt8) (mask : Nat) :
    Packing.index mask xs = (hash mask.toUInt64 xs.toList).toNat := by
  simp [Packing.index,hash,getElem!_def]

theorem index_le (xs : Array UInt8) (mask : Nat) : Packing.index mask xs ≤ mask := by
  unfold Packing.index
  dsimp only
  rw [UInt64.toNat_and]
  exact Nat.le_trans (Nat.and_le_right ..) (Nat.mod_le ..)

theorem index_lt (xs : Array UInt8) (n : Nat) : Packing.index (Packing.count n-1) xs < Packing.count n := by
  have a := index_le xs (Packing.count n-1)
  have b := count_pos n
  omega

end ViveProofs.Codes.Lookup.Producer
