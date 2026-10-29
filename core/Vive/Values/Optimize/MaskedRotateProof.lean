-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Optimize.MaskedRotate
namespace Vive.Values.MaskedRotate

private def lane (w x s : Nat) : Nat :=
  if s ≤ w then
    let low := x % 2^w
    let k := s % w
    ((low >>> k) ||| (low <<< ((w-k) % w)) ||| ((x >>> w) <<< (w-s))) % 2^w
  else (x >>> s) % 2^w

private theorem lane_exact (w x s : Nat) (hw : 0 < w) (width : w < 64) (count : s < 64) :
    lane w x s = ((x >>> s) ||| (x <<< ((64+w-s)%64))) % 2^w := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j < w
  · by_cases zs : s = 0
    · subst s
      have comp : (64+w)%64 = w := by omega
      simp [lane,hw,inside,comp,Nat.not_le_of_lt inside]
    · by_cases last : s = w
      · subst s
        have comp : (64+w-w)%64 = 0 := by omega
        simp [lane,inside,comp, Bool.or_comm]
      · by_cases short : s < w
        · have k : s % w = s := Nat.mod_eq_of_lt short
          have d : w-s < w := by omega
          have dmod : (w-s) % w = w-s := Nat.mod_eq_of_lt d
          have native : (64+w-s)%64 = w-s := by omega
          have rem : j-(w-s) < w := by omega
          by_cases low : j < w-s
          · have range : s+j < w := by omega
            simp [lane, Nat.le_of_lt short, k, dmod, native, inside, range, Nat.not_le_of_lt low]
          · have range : ¬ s+j < w := by omega
            have high : w + (j-(w-s)) = s+j := by omega
            simp [lane, Nat.le_of_lt short, k, dmod, native, inside, range, rem, Nat.le_of_not_gt low, high, Bool.or_comm]
        · have over : ¬s ≤ w := by omega
          have gap : j < (64+w-s)%64 := by omega
          simp [lane, over, inside, Nat.not_le_of_lt gap]
  · by_cases fit : s ≤ w <;> simp [lane,fit,inside]

/-- The emitted unsigned C expression, including the 32- and 64-bit
    truncations. The shift has already been reduced to the low six bits. -/
def nativeValue (w x s : Nat) : Nat :=
  let mask := 2^w - 1
  if s ≤ w then
    let low := (x % 2^32) &&& mask
    let k := s &&& (w-1)
    let d := ((2^32-k)%2^32) &&& (w-1)
    (((low >>> k) ||| ((low <<< d) % 2^32)) ||| ((((x >>> w) <<< (w-s)) % 2^64) % 2^32)) &&& mask
  else (x >>> s) &&& mask

private theorem emitted_lane (w : WordWidth) (small : w ≠ .u64) (x s : Nat) :
    nativeValue w.bits x s = lane w.bits x s := by
  have width : w.bits ≤ 32 := by cases w <;> simp_all [WordWidth.bits]
  have low32 : 2^w.bits ∣ 2^32 := Nat.pow_dvd_pow 2 width
  have low64 : 2^w.bits ∣ 2^64 := Nat.pow_dvd_pow 2 (by omega)
  have native32 : 2^32 ∣ 2^64 := by decide
  have widthMask (n : Nat) : n &&& (w.bits-1) = n % w.bits := by
    cases w
    case u8 => exact Nat.and_two_pow_sub_one_eq_mod n 3
    case u16 => exact Nat.and_two_pow_sub_one_eq_mod n 4
    case u32 => exact Nat.and_two_pow_sub_one_eq_mod n 5
    case u64 => contradiction
  have reverse : ((2^32 - s%w.bits)%2^32)%w.bits = (w.bits-s%w.bits)%w.bits := by
    cases w <;> simp_all only [WordWidth.bits] <;> omega
  unfold nativeValue lane
  split
  · simp only [Nat.and_two_pow_sub_one_eq_mod, widthMask, reverse, Nat.mod_mod_of_dvd _ low32]
    simp only [Nat.or_mod_two_pow, Nat.mod_mod_of_dvd _ low32, Nat.mod_mod_of_dvd _ low64,
      Nat.mod_mod_of_dvd _ native32, Nat.mod_mod]
  · exact Nat.and_two_pow_sub_one_eq_mod _ _


private theorem complement_count (w : WordWidth) (n : UInt64) :
    (UInt64.ofNat w.bits - n).toNat % 64 = (64+w.bits-(n.toNat%64))%64 := by
  have word : (UInt64.ofNat w.bits).toNat = w.bits := by cases w <;> decide
  rw [UInt64.toNat_sub,word]
  have multiple : 64 ∣ 2^64 := by decide
  simp only [Nat.mod_mod_of_dvd _ multiple]
  have h := n.toNat_lt
  omega

private theorem source_nat (w : WordWidth) (small : w ≠ .u64) (x n : UInt64) :
    (Bin.band.eval (Bin.bor.eval (Bin.shr.eval x n)
      (Bin.shl.eval x (Bin.sub.eval (UInt64.ofNat w.bits) n))) (UInt64.ofNat (2^w.bits-1))).toNat =
      ((x.toNat >>> (n.toNat % 64)) ||| (x.toNat <<< ((64+w.bits-(n.toNat%64))%64))) % 2^w.bits := by
  have width : w.bits ≤ 32 := by cases w <;> simp_all [WordWidth.bits]
  have narrow : 2^w.bits ∣ 2^64 := Nat.pow_dvd_pow 2 (by omega)
  have mask : (UInt64.ofNat (2^w.bits-1)).toNat = 2^w.bits-1 := by
    cases w <;> decide
  simp only [Bin.eval,UInt64.toNat_and,mask,Nat.and_two_pow_sub_one_eq_mod,UInt64.toNat_or,
    UInt64.toNat_shiftLeft,UInt64.toNat_shiftRight,complement_count,UInt64.toNat_mod,UInt64.reduceToNat,Nat.mod_mod]
  simp only [Nat.or_mod_two_pow,Nat.mod_mod_of_dvd _ narrow]


/-- The three supported lanes implement the original five checked operations
    for arbitrary source bits and arbitrary 64-bit shift counts. -/
theorem narrowed_eq (w : WordWidth) (small : w ≠ .u64) (x n : UInt64) :
    nativeValue w.bits x.toNat (n.toNat%64) =
      (Bin.band.eval (Bin.bor.eval (Bin.shr.eval x n)
        (Bin.shl.eval x (Bin.sub.eval (UInt64.ofNat w.bits) n))) (UInt64.ofNat (2^w.bits-1))).toNat := by
  rw [emitted_lane w small]
  have positive : 0 < w.bits := by cases w <;> decide
  have width : w.bits < 64 := by cases w <;> simp_all [WordWidth.bits]
  exact (lane_exact _ _ _ positive width (Nat.mod_lt _ (by decide))).trans (source_nat w small x n).symm

/-- Swapping the shifts takes the complementary count as the right shift. -/
theorem narrowed_left_eq (w : WordWidth) (small : w ≠ .u64) (x n : UInt64) :
    nativeValue w.bits x.toNat ((64+w.bits-(n.toNat%64))%64) =
      (Bin.band.eval (Bin.bor.eval (Bin.shl.eval x n)
        (Bin.shr.eval x (Bin.sub.eval (UInt64.ofNat w.bits) n))) (UInt64.ofNat (2^w.bits-1))).toNat := by
  have cancel (a : UInt64) : a - (a - n) = n := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_sub]
    have ha := a.toNat_lt
    have hn := n.toNat_lt
    omega
  rw [← complement_count]
  simpa only [Bin.eval, cancel, UInt64.or_comm] using narrowed_eq w small x (UInt64.ofNat w.bits - n)

end Vive.Values.MaskedRotate
