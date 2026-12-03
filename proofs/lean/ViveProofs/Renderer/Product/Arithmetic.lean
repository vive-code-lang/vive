-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Product.Limbs
import Vive.C.Scalar.Header.Product

/-! C conversions and arithmetic used by the 32-bit digit implementation. -/
namespace ViveProofs.Renderer.Product.Arithmetic
open Vive.C.Scalar Header Header.Product Limbs
variable {s : Bindings} {x y : Expr} {a b : Nat} {ty : CType}

abbrev word (n : Nat) : Number := ⟨.u64,n⟩
abbrev Val (s : Bindings) (x : Expr) (n : Nat) := Eval (environment s) x .u64 n

theorem fits (lt : a < 2^64) : CType.u64.Fits a := by
  change 0 ≤ (a : Int) ∧ (a : Int) ≤ 2^64-1
  omega

private theorem cast (lt : a < 2^64) : CType.u64.convert (a : Int) = a := convert_id (fits lt)

theorem initVar (got : Eval (environment s) x src v) (valid : ty.Fits v) :
    declare s (name,ty,x) = some ((name,⟨ty,v⟩) :: s) := by
  unfold Eval at got
  simp [declare,got,converted,convert_id valid]

theorem initWord (got : Eval (environment s) x src (a : Int)) (bound : a < 2^64) :
    declare s (name,.u64,x) = some ((name,word a) :: s) := initVar got (fits bound)

theorem publish (hi : Val s x a) (lo : Val s y b) (h : a < 2^64) (l : b < 2^64) :
    output s x y = some (word a,word b) := by
  unfold Val Eval at hi lo
  simp [output,hi,lo,converted,cast h,cast l]

theorem right (got : Val s (load key) a) : Val s (hi key) (rest a) := by
  unfold Val Eval hi
  rw [eval_binary .shr got (show Eval _ (.literal .int 32) .int 32 from rfl)]
  change some (Number.mk .u64 ((a : Int) >>> 32)) = _
  simp only [rest,Int.natCast_shiftRight,Nat.shiftRight_eq_div_pow]

theorem take (got : Val s (load key) a) : Eval (environment s) (lo key) .u32 (digit a) := by
  exact eval_cast got .u32

theorem times (left : Val s (load i) a) (right : Val s (load j) b) (h : a < 2^32) (l : b < 2^32) :
    Val s (mul i j) (a*b) := by
  unfold Val Eval mul
  rw [eval_binary .mul left right]
  change some (converted .u64 (CType.u64.convert a * CType.u64.convert b)) = _
  rw [cast (by omega),cast (by omega)]
  simp only [←Int.natCast_mul,converted,cast (mul_lt h l)]

theorem plus (ready : CType.u64.common ty = .u64) (fit : a+b < 2^64)
    (left : Val s x a) (right : Eval (environment s) y ty (b : Int)) : Val s (.binary .add x y) (a+b) := by
  unfold Val Eval
  rw [eval_binary .add left right]
  simp only [binary,ready,cast (a := a) (by omega),cast (a := b) (by omega)]
  change some (converted .u64 (↑(a+b))) = _
  simp only [converted,cast fit]

private theorem left (got : Val s x a) : Val s (.binary .shl x (.literal .int 32)) (a*2^32 % 2^64) := by
  unfold Val Eval
  rw [eval_binary .shl got (show Eval _ (.literal .int 32) .int 32 from rfl)]
  change some (converted .u64 ((a : Int) * 2^32)) = _
  have val : CType.u64.convert ((a : Int) * 2^32) = (a * 2^32 % 2^64 : Nat) := by
    change ((a : Int) * 2^32) % 2^64 = _
    omega
  simp only [converted,val]

private theorem pattern (n : Nat) (fit : n < 2^64) : CType.u64.pattern (n : Int) = n := by
  change n % 2^64 = n
  exact Nat.mod_eq_of_lt fit

private theorem unite (ha : a < 2^64) (hb : b < 2^64) (fit : a ||| b < 2^64) :
    binary .bor (word a) ⟨.u32,b⟩ = some (word (a ||| b)) := by
  change some (converted .u64 (CType.u64.pattern (CType.u64.convert a) ||| CType.u64.pattern (CType.u64.convert b))) = _
  simp only [cast ha,cast hb,pattern _ ha,pattern _ hb,converted,cast fit]

theorem finalLow (upper : Val s (load "carry") (Limbs.carry a b)) (base : Val s (load "ll") (ll a b)) :
    Val s Header.Product.low (Limbs.low a b) := by
  unfold Val Eval Header.Product.low
  rw [eval_binary .bor (left upper) (take base)]
  have hi : Limbs.carry a b * 2^32 % 2^64 < 2^64 := Nat.mod_lt _ (by decide)
  have lo : digit (ll a b) < 2^64 := Nat.lt_trans (digit_lt _) (by decide)
  have eq := combined (Limbs.carry a b) (ll a b)
  rw [unite hi lo (by rw [eq]; exact low_lt _ _),eq]
  rfl

end ViveProofs.Renderer.Product.Arithmetic
