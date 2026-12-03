-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Field

/-! Reassemble the lane with bits shifted in from above the lane.
    If the effective right shift exceeds its width, all surviving
    bits come from that shift. -/
namespace ViveProofs.Renderer.Rotation.Assemble
open Vive.Core.IR (WordWidth)
open Vive.Core.MaskedRotate (assemble rotateLane)
open Vive.C.Scalar (Expr Lookup)
open Vive.C.Scalar.Rotation (tail combine)
open Unsigned (U Val Fits)
variable {w : WordWidth} {g : Lookup} {x y z : Expr} {a n r : Nat}

private theorem upper (small : w ≠ .u64) : Fits .u32 w.bits := by cases w <;> first | contradiction | decide

private theorem offset (small : w ≠ .u64) (input : U g y .u32 n) (ok : n ≤ w.bits) :
    U g (.binary .sub (Vive.C.Scalar.Rotation.int w.bits) y) .u32 (w.bits-n) := by
  have hi : Fits .u32 n := Nat.lt_of_le_of_lt ok (upper small)
  have sub := Unsigned.sub32 (Counts.width small) input rfl (upper small) hi
  have bound := Unsigned.limit small
  rw [show (2^32+w.bits-n)%2^32 = w.bits-n by omega] at sub
  exact sub

theorem inside (small : w ≠ .u64) (high : U g x .u64 (a >>> w.bits)) (shift_ : U g y .u32 n)
    (rotated : U g z w r) (range_ : Fits w r) (short : n ≤ w.bits) :
    U g (combine w z x y) .u32 (assemble w.bits a n r) := by
  have bound := Unsigned.limit small
  have k := offset small shift_ short
  have rolled := Unsigned.shl (w := .u64) high k rfl (by change w.bits - n < 64; omega)
  have truncated := Unsigned.cast rolled .u32
  have boundR := Unsigned.up small range_
  let bits := (((a >>> w.bits) <<< (w.bits-n)) % 2^64) % 2^32
  have boundB : Fits .u32 bits := Unsigned.mod_fits .u32 _
  have joined := Unsigned.bor (w := .u32) rotated truncated (Unsigned.upper small) boundR boundB
  have m := Counts.mask_bound small
  unfold assemble
  rw [if_pos short]
  exact Unsigned.band joined (Counts.literal m) rfl (Nat.or_lt_two_pow boundR boundB) m

theorem outside (small : w ≠ .u64) (source : U g x .u64 a) (fit : Fits .u64 a)
    (shift_ : U g y .u32 n) (valid : n < 64) (far : w.bits < n) :
    U g (tail w x y) .u64 (assemble w.bits a n r) := by
  have read := Unsigned.shr (w := .u64) source shift_ rfl valid
  have m := Counts.mask_bound small
  have m64 : Fits .u64 (2^w.bits-1) := Nat.lt_of_lt_of_le m (by decide)
  unfold assemble
  rw [if_neg (by omega)]
  exact Unsigned.band read (Counts.literal m) rfl (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) fit) m64

theorem result (run : Vive.Core.MaskedRotate.Run) (small : run.width ≠ .u64) (a b : UInt64) :
    let amount := Counts.amount run.width run.leftFirst (b.toNat%64)
    assemble run.width.bits a.toNat amount (rotateLane run.width.bits a.toNat (b.toNat%64) run.leftFirst) =
      (values run a b).result.toNat := by
  have same := lane_result run small a b
  unfold native at same
  dsimp only
  cases d : run.leftFirst <;> rw [d] at same <;> exact same

end ViveProofs.Renderer.Rotation.Assemble
