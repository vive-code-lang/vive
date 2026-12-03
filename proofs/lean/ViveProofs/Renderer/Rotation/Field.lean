-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Counts

/-! Both implementations of the narrow rotation. The builtin performs
    a circular bit permutation, and the portable expression uses two
    shifts of promoted unsigned operands. -/
namespace ViveProofs.Renderer.Rotation.Field
open Vive.Core.IR (WordWidth)
open Vive.Core.MaskedRotate (rotateLane circular circular_eq)
open Vive.C.Scalar (Expr Lookup Number)
open Vive.C.Scalar.Rotation (lane intrinsic)
open Counts (localCount reverse)
open Unsigned (ty U Val Fits)
variable {w : WordWidth} {g : Lookup} {x k : Expr} {a n : Nat}

theorem fit (w : WordWidth) (a n : Nat) (left : Bool) : Fits w (rotateLane w.bits a n left) :=
  Unsigned.mod_fits w _

theorem portable (small : w ≠ .u64) (source : U g x w (a % 2^w.bits)) (count : U g k .u32 (localCount w n))
    (left : Bool) :
    U g (.cast (ty w) (lane w left x k)) w (rotateLane w.bits a n left) := by
  have bits := Unsigned.up small (Unsigned.mod_fits w a)
  have base := Unsigned.exact_cast source bits
  have first := Counts.bounded small n
  have second : reverse w (localCount w n) < 32 := Counts.bounded small _
  have bound : Fits .u32 (localCount w n) := by change localCount w n < 2^32; omega
  have other := Counts.reverse_val small count bound
  have right_fit (k : Nat) : Fits .u32 ((a % 2^w.bits) >>> k) := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) bits
  cases left
  · have lo := Unsigned.shr (w := .u32) base count rfl first
    have hi := Unsigned.shl (w := .u32) base other rfl second
    exact Unsigned.cast (Unsigned.bor (w := .u32) lo hi rfl (right_fit _) (Unsigned.mod_fits .u32 _)) w
  · have hi := Unsigned.shl (w := .u32) base count rfl first
    have lo := Unsigned.shr (w := .u32) base other rfl second
    exact Unsigned.cast (Unsigned.bor (w := .u32) hi lo rfl (Unsigned.mod_fits .u32 _) (right_fit _)) w

theorem count_eq (w : WordWidth) (n : Nat) : localCount w n = n % w.bits := by
  cases w
  · exact Nat.and_two_pow_sub_one_eq_mod n 3
  · exact Nat.and_two_pow_sub_one_eq_mod n 4
  · exact Nat.and_two_pow_sub_one_eq_mod n 5
  · exact Nat.and_two_pow_sub_one_eq_mod n 6

theorem builtin (small : w ≠ .u64) (x n : Nat) (left : Bool) :
    intrinsic w left ⟨ty w,↑(x % 2^w.bits)⟩ ⟨.u32,localCount w n⟩ =
      ⟨ty w,rotateLane w.bits x n left⟩ := by
  have h : Fits w (localCount w n) :=
    Nat.lt_of_lt_of_le (Counts.bounded small n) (by cases w <;> decide)
  have fit := Unsigned.pattern (Unsigned.mod_fits w x)
  have bitvec : BitVec.ofNat w.bits (x % 2^w.bits) = BitVec.ofNat w.bits x := BitVec.eq_of_toNat_eq (by simp)
  rw [← circular_eq w small]
  unfold intrinsic circular
  change (Number.mk (ty w) _) = _
  simp only [show Vive.C.Scalar.Rotation.ty w = ty w from rfl,fit,Unsigned.pattern h,bitvec]
  simp only [count_eq,BitVec.rotateLeft,BitVec.rotateRight,Nat.mod_mod]
  cases left <;> rfl

end ViveProofs.Renderer.Rotation.Field
