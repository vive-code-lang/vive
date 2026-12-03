-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Lanes.Arithmetic
import Vive.Core.Reference.Library.Bytes.Lanes.Bits

/-! Two packed comparisons place an independent high-bit marker
    in each lane. The high-bit bias in the ordering subtract
    prevents borrows, and the equality test adds without carries. -/
namespace Vive.Core.Reference.Library.Bytes.Lanes

private def eqByte (bits : UInt8) := (((bits &&& 127)+127) ||| bits ||| 127) ^^^ 255
private def facts (b : UInt8) :=
  (b &&& 127).toNat = b.toNat % 128 ∧ (b ||| 128).toNat = 128+b.toNat%128 ∧
    eqByte b = (if b=0 then 128 else 0)
private instance (b) : Decidable (facts b) := by unfold facts; infer_instance
set_option maxRecDepth 2048 in
private theorem each (b : UInt8) : facts b := byByte (P := facts) (by decide) b

def atLeast (x y : UInt64) :=
  let order := (x ||| high)-(y &&& low)
  let diff := x ^^^ y
  ((order &&& (diff ^^^ Endian.maxWord)) ||| (x &&& diff)) &&& high
def equalMask (x y : UInt64) :=
  let diff := x ^^^ y
  ((((diff &&& low)+low) ||| diff) ||| low) ^^^ Endian.maxWord

private theorem noCarry (x : UInt64) : NoCarry (lane (x &&& low)) (lane low) 8 := by
  intro i lt; rw [band,lowAt lt,(each _).1]; change _ % 128 + 127 < 256; omega
private theorem noBorrowByte (x y : UInt8) : (y &&& 127).toNat ≤ (x ||| 128).toNat := by
  rw [(each y).1,(each x).2.1]; omega
private theorem noBorrow (x y : UInt64) : NoBorrow (x ||| high) (y &&& low) := by
  intro i lt; rw [band,bor,lowAt lt,highAt lt]; apply noBorrowByte

theorem equal_lane (x y : UInt64) (lt : i<8) :
    lane (equalMask x y) i = if lane x i = lane y i then 128 else 0 := by
  simp only [equalMask,bxor,band,bor,add (noCarry _) lt,lowAt lt,maxAt lt]
  change eqByte (lane x i ^^^ lane y i) = _
  rw [(each _).2.2]; simp only [UInt8.xor_eq_zero_iff]

theorem equal_flag (x y : UInt64) (lt : i<8) : flag (equalMask x y) i = decide (lane x i = lane y i) := by
  rw [flag,equal_lane _ _ lt]; split <;> simp [*] <;> rfl

private theorem order (x y : UInt8) :
    mark ((x ||| 128) - (y &&& 127)) = decide (y.toNat%128 ≤ x.toNat%128) := by
  rw [mark_eq,UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (noBorrowByte x y)),(each x).2.1,(each y).1]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

private theorem select (x y : UInt8) :
    let a := mark x
    let b := mark y
    let same := decide (y.toNat%128 ≤ x.toNat%128)
    ((same && ((a ^^ b) ^^ true)) || (a && (a ^^ b))) = decide (y.toNat ≤ x.toNat) := by
  have u := x.toNat_lt
  have v := y.toNat_lt
  simp only [mark_eq]
  by_cases p : 128 ≤ x.toNat <;> by_cases q : 128 ≤ y.toNat <;> simp [p,q] <;> omega

theorem atLeast_flag (x y : UInt64) (lt : i<8) :
    flag (atLeast x y) i = decide ((lane y i).toNat ≤ (lane x i).toNat) := by
  have a : mark 128 = true := rfl
  have b : mark 255 = true := rfl
  simp only [flag,atLeast,band,bor,bxor,subtract (noBorrow _ _) lt,highAt lt,lowAt lt,maxAt lt,
    mark_and,mark_or,mark_xor,a,b,order,Bool.and_true]
  exact select ..

end Vive.Core.Reference.Library.Bytes.Lanes
