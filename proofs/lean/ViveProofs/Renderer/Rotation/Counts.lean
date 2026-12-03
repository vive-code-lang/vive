-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Unsigned
import Vive.C.Scalar.Rotation

/-! The effective counts in every shift of the C rotation. -/
namespace ViveProofs.Renderer.Rotation.Counts
open Vive.Core.IR (WordWidth)
open Vive.C.Scalar (Expr Lookup)
open Vive.C.Scalar.Rotation
open Unsigned (U Val Fits)
variable {w : WordWidth} {g : Lookup} {x : Expr} {n : Nat}

theorem int_val (n : Nat) (ok : n ≤ 64) : Val g (int n) .int n := by
  apply eval_literal
  change (0 : Int) ≤ n ∧ (n : Int) ≤ 2147483647
  omega

theorem literal (ok : n < 2^32) : U g (unsigned n) .u32 n := by
  apply eval_literal
  change (0 : Int) ≤ n ∧ (n : Int) ≤ 4294967295
  omega

theorem width (small : w ≠ .u64) : Val g (int w.bits) .int w.bits := by
  have := Unsigned.limit small
  exact int_val _ (by omega)

theorem mask_bound (small : w ≠ .u64) : Fits .u32 (2^w.bits-1) :=
  by cases w <;> first | contradiction | decide

theorem initial (input : U g x .u64 n) : U g (incoming x) .u32 (n % 64) := by
  have v := Unsigned.cast input .u32
  have proof := Unsigned.band (w := .u32) v (int_val 63 (by decide)) rfl (Unsigned.mod_fits .u32 n) (by decide)
  change U g (incoming x) .u32 ((n % 2^32) &&& (2^6-1)) at proof
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (by decide : 2^6 ∣ 2^32)] at proof
  exact proof

def amount (w : WordWidth) (left : Bool) (n : Nat) := if left then (64+w.bits-n)%64 else n

theorem amount_bound (left : Bool) (h : n < 64) : amount w left n < 64 := by
  cases left <;> simp [amount] <;> omega

theorem complement (small : w ≠ .u64) (h : n < 64) (input : U g x .u32 n) (left : Bool) :
    U g (distance w left x) .u32 (amount w left n) := by
  cases left
  · exact input
  have hi := Unsigned.limit small
  have smallW : Fits .u32 w.bits := by change w.bits < 2^32; omega
  have smallN : Fits .u32 n := by change n < 2^32; omega
  have sub := Unsigned.sub32 (literal smallW) input rfl smallW smallN
  have proof := Unsigned.band (w := .u32) sub (int_val 63 (by decide)) rfl (Unsigned.mod_fits .u32 _) (by decide)
  have eq : ((2^32+w.bits-n)%2^32) &&& 63 = (64+w.bits-n)%64 := by
    rw [show 63 = 2^6-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [eq] at proof
  exact proof

def localCount (w : WordWidth) (n : Nat) := n &&& (w.bits-1)
def reverse (w : WordWidth) (k : Nat) := localCount w ((2^32-k)%2^32)

theorem bounded (small : w ≠ .u64) (n : Nat) : localCount w n < 32 := by
  have h : localCount w n ≤ w.bits-1 := Nat.and_le_right
  have hi := Unsigned.limit small
  omega

theorem local_val (small : w ≠ .u64) (input : U g x .u32 n) (fit : Fits .u32 n) :
    U g (count w x) .u32 (localCount w n) := by
  have hi := Unsigned.limit small
  apply Unsigned.band input (int_val _ (by omega)) rfl fit
  change w.bits-1 < 2^32
  omega

theorem reverse_val (small : w ≠ .u64) (input : U g x .u32 n) (fit : Fits .u32 n) :
    U g (opposite w x) .u32 (reverse w n) :=
  local_val small (Unsigned.sub32 (literal (n := 0) (by decide)) input rfl (by decide) fit) (Unsigned.mod_fits .u32 _)

theorem high_val (small : w ≠ .u64) (input : U g x .u64 n) : U g (high w x) .u64 (n >>> w.bits) := by
  have hi := Unsigned.limit small
  exact Unsigned.shr input (width small) rfl (by change w.bits < 64; omega)

end ViveProofs.Renderer.Rotation.Counts
