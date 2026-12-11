-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitMask.Pack

namespace Vive.BitMask

private theorem unpack (xs : List α) (p : α → Bool) (i : Nat) (small : i < 64) :
    (xs.foldr (fun x (bits : UInt64) => bits <<< 1 ||| (if p x then 1 else 0)) (0 : UInt64)).toNat.testBit i =
      xs[i]?.any p := by
  induction xs generalizing i with
  | nil => simp
  | cons h xs ih =>
    rw [List.foldr_cons,UInt64.toNat_or,UInt64.toNat_shiftLeft,
      Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    have one (k) : Nat.testBit 1 k = decide (0 = k) := @Nat.testBit_two_pow 0 k
    cases i with
    | zero => cases e : p h <;> simp [e]
    | succ i => cases p h <;> simp [one,small,ih i (by omega)]

theorem wordOf_bit (xs : Array α) (p : α → Bool) (start i : Nat) (small : i < 64) :
    (wordOf xs p start).toNat.testBit i = xs[start+i]?.any p := by
  unfold wordOf Array.foldr
  rw [Array.foldrM_start_stop]
  change ((xs.extract start (start+64)).foldr _ (0 : UInt64)).toNat.testBit i = _
  rw [←Array.foldr_toList,unpack _ _ _ small,Array.getElem?_toList,Array.getElem?_extract]
  by_cases found : start+i < xs.size
  · rw [if_pos (by omega)]
  rw [if_neg (by omega),getElem?_neg xs _ found]

end Vive.BitMask
