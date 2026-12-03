-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Source
import ViveProofs.Renderer.Words.Algebra

/-! Defined integer conversions and unsigned operations used
    in the C rotation block. -/
namespace ViveProofs.Renderer.Rotation.Unsigned
open Vive.Core.IR (WordWidth)
open Vive.C.Scalar
abbrev ty (w : WordWidth) := CType.fixed ⟨false,w⟩
abbrev Fits (w : WordWidth) (v : Nat) := v < 2^w.bits
abbrev Val (g : Lookup) (x : Expr) (t : CType) (n : Nat) := Eval g x t n
abbrev U (g : Lookup) (x : Expr) (w : WordWidth) := Val g x (ty w)
variable {w : WordWidth} {g : Lookup} {x y : Expr} {t u : CType} {a b : Nat}

theorem limit (small : w ≠ .u64) : 0 < w.bits ∧ w.bits ≤ 32 := by cases w <;> first | contradiction | decide

theorem mod_fits (w : WordWidth) (n : Nat) : Fits w (n % 2^w.bits) := Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem up (small : w ≠ .u64) (fits : Fits w n) : Fits .u32 n :=
  Nat.lt_of_lt_of_le fits (by cases w <;> first | contradiction | decide)

theorem cast_value (w : WordWidth) (n : Nat) : (ty w).convert n = (n % 2^w.bits : Nat) := by
  change (n : Int) % 2^w.bits = _
  norm_cast

theorem convert (h : Fits w n) : (ty w).convert n = (n : Int) := by rw [cast_value,Nat.mod_eq_of_lt h]

theorem pattern (h : Fits w n) : (ty w).pattern n = n := by
  change ((n : Int) % 2^w.bits).toNat = n
  change ((ty w).convert n).toNat = n
  rw [convert h]; rfl

theorem cast (h : Val g x t a) (width : WordWidth) :
    U g (.cast (ty width) x) width (a % 2^width.bits) := by
  have cast_ := eval_cast h (ty width)
  rw [cast_value] at cast_
  exact cast_

theorem exact_cast (h : Val g x t a) (ok : Fits w a) : U g (.cast (ty w) x) w a := by
  simpa only [Nat.mod_eq_of_lt ok] using cast h w

theorem upper (small : w ≠ .u64) : (ty w).common .u32 = .u32 := by cases w <;> first | contradiction | rfl

theorem band (hx : Val g x t a) (hy : Val g y u b) (target : t.common u = ty w)
    (l : Fits w a) (r : Fits w b) : U g (.binary .band x y) w (a &&& b) := by
  have fit : Fits w (a &&& b) := Nat.lt_of_le_of_lt Nat.and_le_right r
  unfold U Val Eval
  rw [eval_binary _ hx hy]
  simp only [binary,target,convert l,convert r,pattern l,pattern r,converted,convert fit]

theorem bor (hx : Val g x t a) (hy : Val g y u b) (target : t.common u = ty w)
    (l : Fits w a) (r : Fits w b) : U g (.binary .bor x y) w (a ||| b) := by
  have wrap : ((a ||| b) % 2^w.bits) = a ||| b := by
    rw [Nat.or_mod_two_pow,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r]
  unfold U Val Eval
  rw [eval_binary _ hx hy]
  simp only [binary,target,convert l,convert r,pattern l,pattern r,converted,cast_value,wrap]

theorem shr (hx : Val g x t a) (hy : Val g y u b) (prom : t.promote = ty w) (dist : b < w.bits) :
    U g (.binary .shr x y) w (a >>> b) := by
  unfold U Val Eval
  rw [eval_binary _ hx hy]
  simp only [binary,Vive.C.Scalar.shift,prom]
  change (if (0 : Int) ≤ b ∧ (b : Int) < w.bits then some (Number.mk _ ((a : Int) >>> b)) else none) = _
  rw [if_pos (by omega),Int.natCast_shiftRight]

theorem shl (hx : Val g x t a) (hy : Val g y u b) (prom : t.promote = ty w) (dist : b < w.bits) :
    U g (.binary .shl x y) w ((a <<< b) % 2^w.bits) := by
  unfold U Val Eval
  rw [eval_binary _ hx hy]
  simp only [binary,Vive.C.Scalar.shift,prom]
  change (if (0 : Int) ≤ b ∧ (b : Int) < w.bits then some (converted (ty w) ((a : Int) * 2^b)) else none) = _
  rw [if_pos (by omega),Nat.shiftLeft_eq]
  simp only [converted,← cast_value,Int.natCast_mul,Int.natCast_pow]
  rfl

theorem sub32 (hx : Val g x t a) (hy : Val g y u b) (target : t.common u = ty .u32)
    (l : Fits .u32 a) (r : Fits .u32 b) : U g (.binary .sub x y) .u32 ((2^32 + a - b) % 2^32) := by
  unfold U Val Eval
  rw [eval_binary _ hx hy]
  simp only [binary,target,convert l,convert r]
  change some (Number.mk _ (((a : Int)-b)%2^32)) = _
  change b < 2^32 at r
  have eq : (((a : Int)-b)%2^32) = (((2^32 + a - b)%2^32 : Nat) : Int) := by omega
  rw [eq]

end ViveProofs.Renderer.Rotation.Unsigned
