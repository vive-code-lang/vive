-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Bounds

/-! Upper and lower bounds of generated word operations. Full-width
arithmetic wraps. A checked comparison can narrow the computed value
again, including by checking its sign-bit-biased representation. -/
namespace Vive.Compiler.ValueABI.Results.Interval
open Vive.Core.IR

/-- The entire interval fits in one period of word arithmetic. -/
private def reduce (lo hi : Nat) : Interval :=
  if lo / 2^64 = hi / 2^64 then ⟨lo % 2^64, hi % 2^64⟩ else full

private theorem wrapped {lo hi : Nat} {v : UInt64} (low : lo ≤ n) (high : n ≤ hi) (value : v.toNat = n % 2^64) :
    Covers (reduce lo hi) v := by
  unfold reduce
  split
  · simp only [Covers,value]
    omega
  · exact any _

private def bits (a b : Interval) := (max a.hi b.hi).log2+1
private def bitBound (a b : Interval) : Interval := ⟨0,2^(bits a b)-1⟩

private theorem fitsBits (l : Covers a x) (r : Covers b y) :
    x.toNat < 2^bits a b ∧ y.toNat < 2^bits a b := by
  let n := max a.hi b.hi
  have top : n < 2^(n.log2+1) := by
    by_cases zero : n = 0
    · rw [zero]; exact Nat.two_pow_pos _
    · exact (Nat.log2_lt zero).mp (Nat.lt_succ_self _)
  change _ < 2^(n.log2+1) ∧ _ < 2^(n.log2+1)
  unfold Covers at l r
  omega

/-- Under a path fact `y ≤ x`, subtraction cannot wrap through zero. -/
def difference (a b : Interval) : Interval :=
  ⟨a.lo-b.hi,a.hi-b.lo⟩

theorem difference_cover (l : Covers a x) (r : Covers b y) (ordered : y ≤ x) :
    Covers (difference a b) (x-y) := by
  simp only [Covers,difference,UInt64.toNat_sub_of_le _ _ ordered] at *
  omega

def binary (f : Bin) (a b : Interval) : Interval :=
  match f with
  | .add => reduce (a.lo+b.lo) (a.hi+b.hi)
  | .sub => reduce (2^64-b.hi+a.lo) (2^64-b.lo+a.hi)
  | .mul => reduce (a.lo*b.lo) (a.hi*b.hi)
  | .xor | .bor => bitBound a b
  | .band => ⟨0,min a.hi b.hi⟩
  | .shr => {hi := a.hi}
  | .order => {hi := 2}
  | _ => full

theorem binary_cover (l : Covers a x) (r : Covers b y) : Covers (binary f a b) (f.eval x y) := by
  have ⟨u,v⟩ := fitsBits l r
  unfold Covers at l r
  cases f <;> try exact any _
  case add => exact wrapped (by omega) (by omega) (UInt64.toNat_add x y)
  case sub => exact wrapped (by omega) (by omega) (UInt64.toNat_sub x y)
  case mul => exact wrapped (Nat.mul_le_mul l.1 r.1) (Nat.mul_le_mul l.2 r.2) (UInt64.toNat_mul x y)
  case xor =>
    have := Nat.xor_lt_two_pow u v
    simp only [binary,Covers,Bin.eval,UInt64.toNat_xor,bitBound]
    omega
  case bor =>
    have := Nat.or_lt_two_pow u v
    simp only [binary,Covers,Bin.eval,UInt64.toNat_or,bitBound]
    omega
  case band =>
    have := Nat.and_le_left (n := x.toNat) (m := y.toNat)
    have := Nat.and_le_right (n := x.toNat) (m := y.toNat)
    simp only [binary,Covers,Bin.eval,UInt64.toNat_and]
    omega
  case shr =>
    simp only [binary,Covers,Bin.eval,UInt64.toNat_shiftRight]
    exact ⟨Nat.zero_le _,Nat.le_trans (Nat.shiftRight_le ..) l.2⟩
  case order =>
    simp only [binary,Covers,Bin.eval]
    split <;> first | decide | (split <;> decide)

end Vive.Compiler.ValueABI.Results.Interval
