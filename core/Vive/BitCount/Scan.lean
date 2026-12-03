-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitCount

/-! Reading bits from either end of an unsigned word. The scans work
    for arbitrary widths. For a 64-bit word they specify the two
    constant-time formulas used by Reference. -/
namespace Vive.BitCount

/-- Remove a zero top bit and examine the remaining positions. -/
def leading : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n < 2^k then 1 + leading k n else 0

/-- Remove a zero low bit and examine the shifted word. -/
def trailing : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n % 2 = 0 then 1 + trailing k (n/2) else 0

def scan (side : BitEnd) := match side with
  | .high => leading
  | .low => trailing

@[simp] theorem leading_zero (w : Nat) : leading w 0 = w := by
  induction w <;> simp [leading, *,Nat.add_comm,Nat.two_pow_pos]

@[simp] theorem trailing_zero (w : Nat) : trailing w 0 = w := by
  induction w <;> simp [trailing, *,Nat.add_comm]

theorem leading_pos {n : Nat} (pos : n ≠ 0) (bound : n < 2^w) :
    leading w n + n.log2 + 1 = w := by
  have hi := (Nat.log2_lt pos).mpr bound
  induction w with
  | zero => omega
  | succ w ih =>
    rw [leading]
    split
    · have low : n < 2^w := by assumption
      have := ih low ((Nat.log2_lt pos).mpr low)
      omega
    · have : ¬ n.log2 < w := by rw [Nat.log2_lt pos]; assumption
      omega

/-- Complement within a fixed width. Opposite bits never intersect. -/
private theorem complement {n : Nat} (bound : n < 2^w) : n &&& (2^w - 1 - n) = 0 := by
  induction w generalizing n with
  | zero => have : n = 0 := by omega
            simp [this]
  | succ w ih =>
    rw [Nat.pow_succ] at *
    let m := 2^w*2 - 1 - n
    have half : m/2 = 2^w - 1 - n/2 := by unfold m; omega
    have top : (n &&& m) / 2 = 0 := by rw [Nat.and_div_two,half,ih (by omega)]
    have bit : (n &&& m) % 2 ≠ 1 := by
      intro h
      obtain ⟨h₁,h₂⟩ := Nat.and_mod_two_eq_one.mp h
      unfold m at h₂
      omega
    change n &&& m = 0
    omega

/-- The bit shared by a nonzero word and its two's-complement negative
    occupies exactly the position of its first one. -/
theorem isolate {n : Nat} (pos : n ≠ 0) (bound : n < 2^w) :
    n &&& (2^w - n) = 2 ^ trailing w n := by
  induction w generalizing n with
  | zero => omega
  | succ w ih =>
    rw [Nat.pow_succ] at bound ⊢
    let m := 2^w*2 - n
    change n &&& m = _
    have half : n/2 < 2^w := by omega
    have tail := @Nat.and_div_two n m
    have bit := @Nat.and_mod_two_eq_one n m
    rw [trailing]
    by_cases h : n % 2 = 0
    · have sub : m/2 = 2^w - n/2 := by unfold m; omega
      rw [sub,ih (by omega) half] at tail
      rw [if_pos h,Nat.add_comm 1,Nat.pow_succ]
      omega
    · have sub : m/2 = 2^w - 1 - n/2 := by unfold m; omega
      rw [sub,complement half] at tail
      have : m%2 = 1 := by unfold m; omega
      rw [if_neg h,Nat.pow_zero]
      omega

theorem trailing_pos {n : Nat} (pos : n ≠ 0) (bound : n < 2^w) : trailing w n < w := by
  have small := Nat.and_lt_two_pow n (y := 2^w-n) (by omega : 2^w-n < 2^w)
  rw [isolate pos bound] at small
  have := (Nat.log2_lt (by exact Nat.ne_of_gt (Nat.two_pow_pos _))).mpr small
  rwa [Nat.log2_two_pow] at this

theorem scan_le (side) {n : Nat} (bound : n < 2^w) : scan side w n ≤ w := by
  by_cases h : n = 0
  · cases side <;> simp [scan,h]
  have hi := leading_pos h bound
  have lo := trailing_pos h bound
  cases side <;> simp only [scan] <;> omega

theorem correct (side : BitEnd) (x : UInt64) : (side.count x).toNat = scan side 64 x.toNat := by
  by_cases zero : x = 0
  · cases side <;> simp [scan,BitEnd.count,zero]
  have pos : x.toNat ≠ 0 := fun e => zero (UInt64.toNat_inj.mp e)
  have bound : x.toNat < 2^64 := UInt64.toNat_lt x
  cases side with
  | high =>
    have eq := leading_pos pos bound
    simp [scan,BitEnd.count,zero,UInt64.toNat_ofNat]
    omega
  | low =>
    have sub : (0-x).toNat = 2^64-x.toNat := by rw [UInt64.toNat_sub, UInt64.toNat_zero]; omega
    have lo := isolate pos bound
    have lt := trailing_pos pos bound
    simp only [BitEnd.count,beq_iff_eq,zero,↓reduceIte,UInt64.toNat_and,sub,lo,Nat.log2_two_pow,scan]
    exact Nat.mod_eq_of_lt (by omega)

end Vive.BitCount
