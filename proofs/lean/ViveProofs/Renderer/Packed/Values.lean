-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Packed.Terms
import ViveProofs.Arithmetic.Packed.Evaluation
import ViveProofs.Renderer.Expressions

/-! C expression results for unsigned lane operands. The 64-bit
    accumulator and the narrower lane have distinct moduli. -/
namespace ViveProofs.Renderer.Packed
open Vive.Core.IR (LaneWidth LaneOp)
open Vive.C.Scalar
open Vive.C.Scalar.Packed (ty int)
open Arithmetic.Packed (field field_lt)
variable {w : LaneWidth} {get : Lookup} {x y : Expr} {a b n k i : Nat}
variable {t : CType}

abbrev Val (get : Lookup) (e : Expr) (t : CType) (n : Nat) := Eval get e t n
abbrev num (v : Nat) : Number := ⟨.u64,v⟩
abbrev U (get : Lookup) (e : Expr) := Val get e .u64
abbrev size (w : LaneWidth) := 64 / w.bits
abbrev base (w : LaneWidth) := 2 ^ w.bits
abbrev Fits (w : LaneWidth) (n : Nat) := n < base w

theorem small (h : Fits w n) : n < 2^32 :=
  Nat.lt_of_lt_of_le h (by cases w <;> decide)

theorem big (h : Fits w n) : n < 2^64 := by have := small h; omega

theorem bound (h : i < size w) : i * w.bits < 64 ∧ (i+1)*w.bits ≤ 64 := by
  cases w <;> simp [size,LaneWidth.bits] at * <;> omega

theorem byte (w : LaneWidth) : 0 < w.bits ∧ w.bits ≤ 32 := by cases w <;> decide

theorem upper (h : n < 2^64) : CType.u64.Fits n := by
  change 0 ≤ (n : Int) ∧ (n : Int) ≤ 18446744073709551615
  omega

theorem wrap (n : Nat) : CType.u64.convert n = (n % 2^64 : Nat) := by
  change (n : Int) % 2^64 = _
  norm_cast

theorem exact64 (h : n < 2^64) : CType.u64.convert n = n := convert_id (upper h)

theorem lit (h : n ≤ 64) : Val get (int n) .int n := eval_literal (int_literal h)

theorem truncate (w : LaneWidth) (n : Nat) : (ty w).convert n = (n % base w : Nat) := by
  cases w <;> change (n : Int) % 2^_ = _ <;> norm_cast

theorem low (w : LaneWidth) (n : Nat) : n % 2^64 % base w = n % base w :=
  Nat.mod_mod_of_dvd n (by cases w <;> decide)

theorem narrow (w : LaneWidth) (v : Val get x t n) : Val get (.cast (ty w) x) (ty w) (n % base w) := by
  simpa only [truncate] using eval_cast v (ty w)

theorem extend (v : Val get x t n) (h : n < 2^64) : U get (.cast .u64 x) n := eval_cast_eq v (upper h)

def truncateExpr (w : LaneWidth) (x : Expr) := Expr.cast .u64 (.cast (ty w) x)

theorem convert (w : LaneWidth) (v : Val get x t n) : U get (truncateExpr w x) (n % base w) :=
  extend (narrow w v) (big (w := w) (Nat.mod_lt _ (Nat.two_pow_pos _)))

theorem retain (v : Val get x t n) (h : Fits w n) : U get (truncateExpr w x) n := by
  simpa only [Nat.mod_eq_of_lt h] using convert w v

theorem shr (vx : U get x a) (vy : Val get y t k) (range : k < 64) :
    U get (.binary .shr x y) (a / 2^k) := by
  unfold U Val Eval
  rw [eval_binary _ vx vy]
  change (if (0 : Int) ≤ k ∧ (k : Int) < 64 then some (Number.mk .u64 ((a : Int) >>> k)) else none) = _
  rw [if_pos (by omega),Int.natCast_shiftRight,Nat.shiftRight_eq_div_pow]

theorem shl (vx : U get x a) (vy : Val get y t k) (range : k < 64) :
    U get (.binary .shl x y) (a * 2^k % 2^64) := by
  unfold U Val Eval
  rw [eval_binary _ vx vy]
  change (if (0 : Int) ≤ k ∧ (k : Int) < 64 then some (Number.mk .u64 ((↑a * (2 : Int)^k) % 2^64)) else none) = _
  rw [if_pos (by omega)]
  simp [Int.natCast_pow]

theorem placed (h : i < size w) (v : Fits w n) : n * 2^(i*w.bits) < 2^64 := by
  calc
    _ < 2^w.bits * 2^(i*w.bits) := Nat.mul_lt_mul_of_pos_right v (Nat.two_pow_pos _)
    _ = 2^((i+1)*w.bits) := by rw [Nat.add_mul,Nat.one_mul,Nat.pow_add,Nat.mul_comm]
    _ ≤ 2^64 := Nat.pow_le_pow_right (by decide) (bound h).2

theorem product (va : Fits w a) (vb : Fits w b) : a*b < 2^64 := by
  calc
    _ ≤ a * 2^32 := Nat.mul_le_mul_left a (Nat.le_of_lt (small vb))
    _ < 2^32 * 2^32 := Nat.mul_lt_mul_of_pos_right (small va) (Nat.two_pow_pos _)
    _ = 2^64 := rfl

theorem term_fit (op : LaneOp) (w : LaneWidth) (a b i : Nat) : Arithmetic.Packed.term op w.bits a b i < 2^64 := by
  cases h : Arithmetic.Packed.reduces op
  · exact big (Arithmetic.Packed.term_lt h ..)
  · cases op <;> try contradiction
    · exact big (field_lt ..)
    · exact product (w := w) (field_lt ..) (field_lt ..)

end ViveProofs.Renderer.Packed
