-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Bounds
import Vive.Core.StoredWord.Scalar.Proof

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
  | _ => {hi := Core.StoredWord.binaryUpper f none none a.hi b.hi}

theorem binary_cover (l : Covers a x) (r : Covers b y) : Covers (binary f a b) (f.eval x y) := by
  have upper : Covers {hi := Core.StoredWord.binaryUpper f none none a.hi b.hi} (f.eval x y) :=
    ⟨Nat.zero_le _,Core.StoredWord.binaryUpper_sound (l := none) (r := none) l.2 r.2 (by simp) (by simp)⟩
  unfold Covers at l r
  cases f <;> try exact upper
  case add => exact wrapped (by omega) (by omega) (UInt64.toNat_add x y)
  case sub => exact wrapped (by omega) (by omega) (UInt64.toNat_sub x y)
  case mul => exact wrapped (Nat.mul_le_mul l.1 r.1) (Nat.mul_le_mul l.2 r.2) (UInt64.toNat_mul x y)

end Vive.Compiler.ValueABI.Results.Interval
