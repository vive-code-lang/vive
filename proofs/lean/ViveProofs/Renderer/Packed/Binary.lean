-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Packed.Values
import ViveProofs.Renderer.ExpressionTypes

/-! Evaluate unsigned C arithmetic on natural-number operands,
    keeping track of the common type selected after promotion. -/
namespace ViveProofs.Renderer.Packed
open Vive.C.Scalar
variable {get : Lookup} {x y c : Expr} {a b n : Nat} {t u : CType}

private theorem arithmetic64 (n : Nat) : arithmetic .u64 n = some ⟨.u64,(n % 2^64 : Nat)⟩ := by
  change some (Number.mk .u64 (CType.u64.convert n)) = _
  rw [wrap]

theorem add64 (a b : Nat) : binary .add (num a) (num b) = some (num ((a+b)%2^64)) := by
  change arithmetic .u64 (CType.u64.convert a + CType.u64.convert b) = _
  rw [wrap,wrap,← Int.natCast_add,arithmetic64,Nat.add_mod_mod,Nat.mod_add_mod]

theorem plus (hx : U get x a) (hy : U get y b) : U get (.binary .add x y) ((a+b)%2^64) :=
  (eval_binary _ hx hy).trans (add64 a b)

theorem times (hx : U get x a) (hy : U get y b) :
    U get (.binary .mul x y) (a*b%2^64) := by
  refine (eval_binary _ hx hy).trans ?_
  change arithmetic .u64 (CType.u64.convert a * CType.u64.convert b) = _
  rw [wrap,wrap,← Int.natCast_mul,arithmetic64,Nat.mul_mod_mod,Nat.mod_mul_mod]

theorem minus (hx : Val get x t a) (hy : U get y b) (bound : b < 2^64)
    (common : t.common .u64 = .u64 := by rfl) :
    U get (.binary .sub x y) ((2^64+a-b)%2^64) := by
  refine (eval_binary _ hx hy).trans ?_
  simp only [binary,common]
  change some (Number.mk .u64 (((a : Int)%2^64 - (b : Int)%2^64)%2^64)) = _
  congr 2
  omega

theorem subtract (hx : Val get x t a) (hy : U get y b) (h : b ≤ a) (fit : a < 2^64)
    (common : t.common .u64 = .u64 := by rfl) : U get (.binary .sub x y) (a-b) := by
  have eq : (2^64+a-b)%2^64 = a-b := by omega
  simpa only [eq] using minus hx hy (Nat.lt_of_le_of_lt h fit) common

theorem less (hx : U get x a) (hy : U get y b) (l : a < 2^64) (r : b < 2^64) :
    Test get (.binary .lt x y) (decide (a < b)) := by
  refine (eval_binary _ hx hy).trans ?_
  change some (truth (CType.u64.convert a < CType.u64.convert b)) = _
  simp [exact64 l,exact64 r]

theorem select (h : Test get c flag) (l : Val get x t a) (r : U get y b)
    (left : a < 2^64) (right : b < 2^64) (common : t.common .u64 = .u64 := by rfl) :
    U get (.cond c x y) (if flag then a else b) := by
  have result := choose h l r
  rw [common] at result
  cases flag <;> simpa only [Bool.false_eq_true,↓reduceIte,exact64 left,exact64 right] using result

private theorem pattern (fit : n < 2^64) : CType.u64.pattern (CType.u64.convert n) = n := by
  change (CType.u64.convert (CType.u64.convert n)).toNat = _
  rw [exact64 fit,exact64 fit]
  rfl

private theorem bitwise (f : Nat → Nat → Nat) (left : a < 2^64) (right : b < 2^64) (bound : f a b < 2^64) :
    converted .u64 (f (CType.u64.pattern (CType.u64.convert a)) (CType.u64.pattern (CType.u64.convert b))) =
      Number.mk .u64 (f a b) := by
  rw [pattern left,pattern right,converted,exact64 bound]

theorem band (hx : U get x a) (hy : Val get y t b) (l : a < 2^64) (r : b < 2^64)
    (common : CType.u64.common t = .u64 := by rfl) : U get (.binary .band x y) (a &&& b) := by
  refine (eval_binary _ hx hy).trans ?_
  simp only [binary,common]
  exact congrArg some (bitwise (· &&& ·) l r (Nat.and_lt_two_pow a r))

theorem or64 (l : a < 2^64) (r : b < 2^64) : binary .bor (num a) (num b) = some (num (a ||| b)) :=
  congrArg some (bitwise (· ||| ·) l r (Nat.or_lt_two_pow l r))

theorem bor (hx : U get x a) (hy : U get y b) (l : a < 2^64) (r : b < 2^64) :
    U get (.binary .bor x y) (a ||| b) :=
  (eval_binary _ hx hy).trans (or64 l r)

theorem xor (hx : U get x a) (hy : U get y b) (l : a < 2^64) (r : b < 2^64) :
    U get (.binary .xor x y) (a ^^^ b) :=
  (eval_binary _ hx hy).trans (congrArg some (bitwise (· ^^^ ·) l r (Nat.xor_lt_two_pow l r)))

end ViveProofs.Renderer.Packed
