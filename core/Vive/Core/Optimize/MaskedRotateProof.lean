-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.MaskedRotate
namespace Vive.Core.MaskedRotate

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

/-- The C fallback rotates the low lane with 32-bit unsigned shifts. The
    corresponding host builtin rotates the same bits modulo the lane width. -/
def rotateLane (w x n : Nat) (left : Bool) : Nat :=
  let low := x % 2^w
  let k := n &&& (w-1)
  let d := ((2^32-k)%2^32) &&& (w-1)
  (if left then ((low <<< k) % 2^32) ||| (low >>> d)
   else (low >>> k) ||| ((low <<< d) % 2^32)) % 2^w

def assemble (w x s rotated : Nat) : Nat :=
  let mask := 2^w - 1
  if s ≤ w then
    (rotated ||| ((((x >>> w) <<< (w-s)) % 2^64) % 2^32)) &&& mask
  else (x >>> s) &&& mask

def nativeValue (w x s : Nat) : Nat :=
  assemble w x s (rotateLane w x s false)

def nativeLeftValue (w x n : Nat) : Nat :=
  assemble w x ((64+w-n%64)%64) (rotateLane w x (n%64) true)

private theorem widthMask (w : WordWidth) (small : w ≠ .u64) (n : Nat) :
    n &&& (w.bits-1) = n % w.bits := by
  cases w
  case u8 => exact Nat.and_two_pow_sub_one_eq_mod n 3
  case u16 => exact Nat.and_two_pow_sub_one_eq_mod n 4
  case u32 => exact Nat.and_two_pow_sub_one_eq_mod n 5
  case u64 => contradiction

private theorem reverseCount (w : WordWidth) (small : w ≠ .u64) (n : Nat) :
    ((2^32 - n%w.bits)%2^32)%w.bits = (w.bits-n%w.bits)%w.bits := by
  cases w <;> simp_all only [IR.WordWidth.bits] <;> omega

def circular (w : WordWidth) (x n : Nat) (left : Bool) :=
  let bits := BitVec.ofNat w.bits x
  if left then (bits.rotateLeft n).toNat else (bits.rotateRight n).toNat

/-- A circular permutation on the low bits gives exactly the same field
    as the two unsigned 32-bit operations after narrowing. -/
theorem circular_eq (w : WordWidth) (small : w ≠ .u64) (x n : Nat) (left : Bool) :
    circular w x n left = rotateLane w.bits x n left := by
  have pos : 0 < w.bits := by cases w <;> decide
  have width : w.bits ≤ 32 := by cases w <;> simp_all [IR.WordWidth.bits]
  have low32 : 2^w.bits ∣ 2^32 := Nat.pow_dvd_pow 2 width
  have count : n % w.bits < w.bits := Nat.mod_lt n pos
  have room : x % 2^w.bits < 2^w.bits := Nat.mod_lt x (Nat.pow_pos (by decide))
  have fits (k : Nat) : ((x % 2^w.bits) >>> k) % 2^w.bits = (x % 2^w.bits) >>> k :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) room)
  unfold circular rotateLane
  simp only [widthMask w small,reverseCount w small,BitVec.toNat_rotateLeft,BitVec.toNat_rotateRight,BitVec.toNat_ofNat]
  by_cases zero : n % w.bits = 0
  · cases left <;> simp [zero,Nat.or_mod_two_pow,Nat.mod_mod_of_dvd _ low32, Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt room]
  · have d : (w.bits - n%w.bits)%w.bits = w.bits - n%w.bits := Nat.mod_eq_of_lt (by omega)
    cases left <;> simp only [Bool.false_eq_true,↓reduceIte,d,Nat.or_mod_two_pow,Nat.mod_mod_of_dvd _ low32,fits]

private theorem emitted_lane (w : WordWidth) (small : w ≠ .u64) (x s : Nat) :
    nativeValue w.bits x s = lane w.bits x s := by
  have width : w.bits ≤ 32 := by cases w <;> simp_all [IR.WordWidth.bits]
  have low32 : 2^w.bits ∣ 2^32 := Nat.pow_dvd_pow 2 width
  have low64 : 2^w.bits ∣ 2^64 := Nat.pow_dvd_pow 2 (by omega)
  have native32 : 2^32 ∣ 2^64 := by decide
  unfold nativeValue assemble rotateLane lane
  split
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.and_two_pow_sub_one_eq_mod, widthMask w small,
      reverseCount w small, Nat.or_mod_two_pow, Nat.mod_mod_of_dvd _ low32,
      Nat.mod_mod_of_dvd _ low64, Nat.mod_mod_of_dvd _ native32, Nat.mod_mod]
  · exact Nat.and_two_pow_sub_one_eq_mod _ _

private theorem left_lane (w : WordWidth) (small : w ≠ .u64) (x n : Nat) :
    nativeLeftValue w.bits x n = nativeValue w.bits x ((64+w.bits-n%64)%64) := by
  have counts : ((64+w.bits-n%64)%64)%w.bits = (w.bits-(n%64)%w.bits)%w.bits ∧
      (w.bits-((64+w.bits-n%64)%64)%w.bits)%w.bits = (n%64)%w.bits := by
    cases w <;> simp_all only [IR.WordWidth.bits] <;> omega
  apply congrArg (assemble w.bits x ((64+w.bits-n%64)%64))
  simp only [rotateLane, Bool.false_eq_true, ↓reduceIte, widthMask w small, reverseCount w small]
  rw [counts.2, counts.1, Nat.or_comm]

private theorem complement_count (w : WordWidth) (n : UInt64) :
    (UInt64.ofNat w.bits - n).toNat % 64 = (64+w.bits-(n.toNat%64))%64 := by
  have word : (UInt64.ofNat w.bits).toNat = w.bits := by cases w <;> decide
  rw [UInt64.toNat_sub,word]
  have multiple : 64 ∣ 2^64 := by decide
  simp only [Nat.mod_mod_of_dvd _ multiple]
  have h := n.toNat_lt
  omega

private theorem source_nat (w : WordWidth) (small : w ≠ .u64) (x n : UInt64) :
    ((.band : Bin).eval ((.bor : Bin).eval ((.shr : Bin).eval x n)
      ((.shl : Bin).eval x ((.sub : Bin).eval (UInt64.ofNat w.bits) n))) (UInt64.ofNat (2^w.bits-1))).toNat =
      ((x.toNat >>> (n.toNat % 64)) ||| (x.toNat <<< ((64+w.bits-(n.toNat%64))%64))) % 2^w.bits := by
  have width : w.bits ≤ 32 := by cases w <;> simp_all [IR.WordWidth.bits]
  have narrow : 2^w.bits ∣ 2^64 := Nat.pow_dvd_pow 2 (by omega)
  have mask : (UInt64.ofNat (2^w.bits-1)).toNat = 2^w.bits-1 := by
    cases w <;> decide
  simp only [IR.Bin.eval,UInt64.toNat_and,mask,Nat.and_two_pow_sub_one_eq_mod,UInt64.toNat_or,
    UInt64.toNat_shiftLeft,UInt64.toNat_shiftRight,complement_count,UInt64.toNat_mod,UInt64.reduceToNat,Nat.mod_mod]
  simp only [Nat.or_mod_two_pow,Nat.mod_mod_of_dvd _ narrow]


/-- The three supported lanes implement the original five checked operations
    for arbitrary source bits and arbitrary 64-bit shift counts. -/
theorem narrowed_eq (w : WordWidth) (small : w ≠ .u64) (x n : UInt64) :
    nativeValue w.bits x.toNat (n.toNat%64) =
      ((.band : Bin).eval ((.bor : Bin).eval ((.shr : Bin).eval x n)
        ((.shl : Bin).eval x ((.sub : Bin).eval (UInt64.ofNat w.bits) n))) (UInt64.ofNat (2^w.bits-1))).toNat := by
  rw [emitted_lane w small]
  have positive : 0 < w.bits := by cases w <;> decide
  have width : w.bits < 64 := by cases w <;> simp_all [IR.WordWidth.bits]
  exact (lane_exact _ _ _ positive width (Nat.mod_lt _ (by decide))).trans (source_nat w small x n).symm

/-- Swapping the shifts takes the complementary count as the right shift. -/
theorem narrowed_left_eq (w : WordWidth) (small : w ≠ .u64) (x n : UInt64) :
    nativeLeftValue w.bits x.toNat n.toNat =
      ((.band : Bin).eval ((.bor : Bin).eval ((.shl : Bin).eval x n)
        ((.shr : Bin).eval x ((.sub : Bin).eval (UInt64.ofNat w.bits) n))) (UInt64.ofNat (2^w.bits-1))).toNat := by
  have cancel (a : UInt64) : a - (a - n) = n := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_sub]
    have ha := a.toNat_lt
    have hn := n.toNat_lt
    omega
  rw [left_lane w small, ← complement_count]
  simpa only [IR.Bin.eval, cancel, UInt64.or_comm] using narrowed_eq w small x (UInt64.ofNat w.bits - n)

end Vive.Core.MaskedRotate
