-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Packed.Vector.Point

/-! The shuffle intrinsics draw from a concatenated pair of vectors.
    The dot-product converts both factors to the widened unsigned
    type before multiplying, retaining every bit of each product. -/
namespace ViveProofs.Renderer.Packed.SIMD
open Vive.Core.IR
open Vive.C.Scalar.Packed
open Vive.C.Scalar.Packed.Vector (Code code operation shuffle order)
open Arithmetic.Packed (term field_lt)
variable {w : LaneWidth} {a b i start : Nat} {op : LaneOp}

theorem wide (w : LaneWidth) : base w ≤ 2^(2*w.bits) ∧ 2^(2*w.bits) ≤ 2^(min 64 (4*w.bits)) := by
  cases w <;> decide

theorem full_product (ha : Fits w a) (hb : Fits w b) : a*b < 2^(2*w.bits) := by
  have x := Nat.mul_le_mul_left a (Nat.le_of_lt hb)
  have y := Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos w.bits)
  calc
    _ ≤ a * base w := x
    _ < 2^w.bits * 2^w.bits := y
    _ = 2^(2*w.bits) := by rw [Nat.two_mul,Nat.pow_add]

private theorem widened (ha : Fits w a) : a % 2^(2*w.bits) = a :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha (wide w).1)

private theorem multiplied (ha : Fits w a) (hb : Fits w b) :
    ((a % 2^(2*w.bits)) * (b % 2^(2*w.bits))) % 2^(2*w.bits) % 2^(min 64 (4*w.bits)) = a*b := by
  have h := full_product ha hb
  rw [widened ha,widened hb,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (wide w).2)]

private theorem even (w : LaneWidth) : size w % 2 = 0 := by cases w <;> decide

private theorem wider (h : i < size w) (start_ok : start ≤ half w) :
    shuffle w false a b (order w start i) = some (if i%2=0 then part w a (start+i/2) else 0) := by
  have pos := even w
  have idx : start+i/2 < size w := by unfold half at start_ok; omega
  by_cases odd : i%2=0
  · simp only [order,odd,if_true,shuffle,Nat.add_zero]
    rw [if_pos idx]; rfl
  · simp only [order,odd,if_false,shuffle]
    have lo : ¬ start+i/2+Vector.size w < Vector.size w := by omega
    have hi : start+i/2+Vector.size w < 2*Vector.size w := by change _ < 2*size w; change _ + size w < _; omega
    rw [if_neg lo,if_pos hi]; rfl

private theorem pack_pair (h : i < size w) :
    shuffle w true a b (2*i) = some (term .pack w.bits a b i) := by
  have pos := even w
  change (if 2*i < size w then some (part w a (2*i))
    else if 2*i < 2*size w then some (part w b (2*i-size w)) else none) =
    some (if i < size w/2 then part w a (2*i) else part w b (2*(i-size w/2)))
  by_cases low : i < size w/2
  · rw [if_pos (by omega),if_pos low]
  · rw [if_neg (by omega),if_pos (by omega),if_neg low,show 2*i-size w = 2*(i-size w/2) by omega]

theorem item (op : LaneOp) (w : LaneWidth) (a b : UInt64) (i : Nat) (ok : i < size w) :
    (code op w).item w a b i = some (term op w.bits a.toNat b.toNat i) := by
  have hx : Fits w (Vector.field w a.toNat i) := field_lt ..
  have hy : Fits w (Vector.field w b.toNat i) := field_lt ..
  have at_ (f : Nat → Nat) : ((List.range (Vector.size w)).map f)[i]? = some (f i) := by
    have h : i < Vector.size w := ok
    simp [h]
  have each (f : LaneOp) (e : Vive.C.Scalar.Expr) (hr : operation f w = .element e) :
      (code f w).item w a b i = some (term f w.bits a.toNat b.toNat i) := by
    simp only [Code.item,code,hr]
    exact element _ hr a b i
  cases op <;> first | exact each _ _ rfl | skip
  case sum =>
    change some (Vector.field w a.toNat i % 2^(2*w.bits)) = _
    rw [widened hx]; rfl
  case dot =>
    change some (((Vector.field w a.toNat i % 2^(2*w.bits)) * (Vector.field w b.toNat i % 2^(2*w.bits))) %
      2^(2*w.bits) % 2^(min 64 (4*w.bits))) = _
    rw [multiplied hx hy]; rfl
  case pack =>
    simp only [Code.item,code,operation,at_]
    exact pack_pair ok
  case widenLo =>
    simp only [Code.item,code,operation,at_]
    change shuffle _ _ _ _ _ = some (if i%2=0 then part w a.toNat (i/2) else 0)
    simpa only [Nat.zero_add] using wider (a := a.toNat) (b := b.toNat) ok (Nat.zero_le _)
  case widenHi =>
    simp only [Code.item,code,operation,at_]
    exact wider ok (Nat.le_refl _)

end ViveProofs.Renderer.Packed.SIMD
