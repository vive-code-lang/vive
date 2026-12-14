-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Words
import ViveProofs.Renderer.Product.Wide
import ViveProofs.Renderer.Shift.Helper

/-! Operations of C's unsigned 64-bit type. The operands retain that
    type under promotion. Each shift count is masked before use. -/

namespace ViveProofs.Renderer.Words
open Vive.Core Native
open Vive.C.Scalar
open Renderer.Workers (WordVal word_cast)
variable {get : Lookup} {x y : Expr} {a b : UInt64}

abbrev number (n : UInt64) : Number := ⟨.u64,n.toNat⟩

private theorem pattern (x : UInt64) : CType.u64.pattern x.toNat = x.toNat := by
  rw [u64_pattern,intWord_nat]

theorem add (a b : UInt64) : binary .add (number a) (number b) = some (number (a+b)) := by
  change some (converted .u64 (CType.u64.convert a.toNat + CType.u64.convert b.toNat)) = _
  rw [word_cast,word_cast]
  change some (Number.mk .u64 ((_ + _) % (2^64))) = _
  simp [number,UInt64.toNat_add]

theorem sub (a b : UInt64) : binary .sub (number a) (number b) = some (number (a-b)) := by
  change some (converted .u64 (CType.u64.convert a.toNat - CType.u64.convert b.toNat)) = _
  rw [word_cast,word_cast]
  change some (Number.mk .u64 ((_ - _) % (2^64))) = _
  simp [number,UInt64.toNat_sub]
  have bound := b.toNat_lt
  omega

theorem mul (a b : UInt64) : binary .mul (number a) (number b) = some (number (a*b)) := by
  change some (converted .u64 (CType.u64.convert a.toNat * CType.u64.convert b.toNat)) = _
  rw [word_cast,word_cast]
  change some (Number.mk .u64 ((_ * _) % (2^64))) = _
  simp [number,UInt64.toNat_mul]

private theorem patterns (f : Nat → Nat → Nat) (n : UInt64)
    (eq : f a.toNat b.toNat = n.toNat) :
    some (converted .u64 (f (CType.u64.pattern (CType.u64.convert a.toNat))
                       (CType.u64.pattern (CType.u64.convert b.toNat)))) = some (number n) := by
  rw [word_cast,word_cast,pattern,pattern,eq]
  simp only [converted,word_cast]

theorem band (a b : UInt64) : binary .band (number a) (number b) = some (number (a &&& b)) :=
  patterns (· &&& ·) _ (UInt64.toNat_and a b).symm

theorem bor (a b : UInt64) : binary .bor (number a) (number b) = some (number (a ||| b)) :=
  patterns (· ||| ·) _ (UInt64.toNat_or a b).symm

theorem xor (a b : UInt64) : binary .xor (number a) (number b) = some (number (a ^^^ b)) :=
  patterns (· ^^^ ·) _ (UInt64.toNat_xor a b).symm

theorem mask (b : UInt64) : binary .band (number b) ⟨.int,63⟩ = some (number (b % 64)) := by
  change binary .band (number b) (number 63) = _
  rw [band]
  have eq : b &&& 63 = b % 64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and,UInt64.toNat_mod]
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  rw [eq]

theorem shl (a b : UInt64) :
    binary .shl (number a) (number (b % 64)) = some (number (a <<< (b % 64))) := by
  let n := (b % 64).toNat
  have bound : n < 64 := by simp [n,UInt64.toNat_mod]; omega
  change (if (0 : Int) ≤ n ∧ (n : Int) < 64 then
    some (Number.mk .u64 ((a.toNat * (2 : Int)^n) % 2^64)) else none) = _
  rw [if_pos (by omega)]
  simp only [number,UInt64.toNat_shiftLeft,Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt bound]
  simp [n,Int.natCast_pow]

theorem shr (a b : UInt64) :
    binary .shr (number a) (number (b % 64)) = some (number (a >>> (b % 64))) := by
  let n := (b % 64).toNat
  have bound : n < 64 := by simp [n,UInt64.toNat_mod]; omega
  change (if (0 : Int) ≤ n ∧ (n : Int) < 64 then
    some (Number.mk .u64 ((a.toNat : Int) >>> n)) else none) = _
  rw [if_pos (by omega)]
  simp only [number,UInt64.toNat_shiftRight,Int.natCast_shiftRight]
  rw [Nat.mod_eq_of_lt bound]

theorem cmp (c : Cmp) (hx : WordVal get x a) (hy : WordVal get y b) :
    Test get (ScalarC.Workers.compare c x y) (c.eval a b) := by
  unfold Test ScalarC.Workers.compare
  rw [eval_binary _ hx hy]
  cases c <;> simp [binary,common_self,show CType.u64.promote = .u64 from rfl,word_cast,IR.Cmp.eval,
    UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,UInt64.toNat_inj]
  apply congrArg truth
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,Int.ofNat_inj,UInt64.toNat_inj]

theorem ge (a b : UInt64) :
    binary .ge (number a) (number b) = some (truth (b.toNat ≤ a.toNat)) := by
  change some (truth (CType.u64.convert a.toNat ≥ CType.u64.convert b.toNat)) = _
  simp [word_cast]

theorem gt (a b : UInt64) :
    binary .gt (number a) (number b) = some (truth (b.toNat < a.toNat)) := by
  change some (truth (CType.u64.convert a.toNat > CType.u64.convert b.toNat)) = _
  simp [word_cast]

theorem order (hx : WordVal get x a) (hy : WordVal get y b) :
    WordVal get (ScalarC.Workers.wordBinary .order x y) (IR.Bin.order.eval a b) := by
  have l := cmp .lt hx hy
  unfold Test ScalarC.Workers.compare at l
  have g := (eval_binary .gt hx hy).trans (gt a b)
  have u : WordVal get (.cond (.binary .lt x y) (.literal .u64 0) (.literal .u64 1)) (if a < b then 0 else 1) := by
    unfold WordVal Eval
    rw [Expr.eval, l]
    by_cases h : a < b <;> simp only [IR.Cmp.eval,h,decide_true,decide_false,↓reduceIte] <;> rfl
  have v : WordVal get (.cond (.binary .gt x y) (.literal .u64 1) (.literal .u64 0)) (if b < a then 1 else 0) := by
    unfold WordVal Eval
    rw [Expr.eval, g]
    by_cases h : b < a <;> simp only [← UInt64.lt_iff_toNat_lt,h,decide_true,decide_false,↓reduceIte] <;> rfl
  have sum := (eval_binary .add u v).trans (add _ _)
  have rank : IR.Bin.order.eval a b = (if a < b then 0 else 1) + (if b < a then 1 else 0) := by
    simp only [IR.Bin.eval,beq_iff_eq,← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt]
    split <;> split <;> (try split) <;> first | rfl | omega
  rw [rank]
  exact sum

theorem eval_masked (hy : WordVal get y b) :
    WordVal get (ScalarC.Workers.masked y) (b % 64) :=
  (eval_binary .band hy (show Eval get (.literal .int 63) .int 63 from rfl)).trans (mask b)

theorem binary_u64 (f : Bin) (hx : WordVal get x a) (hy : WordVal get y b) :
    WordVal get (ScalarC.Workers.wordBinary f x y) (f.eval a b) := by
  cases f <;> simp only [ScalarC.Workers.wordBinary]
  case order => exact order hx hy
  case mulHi => exact Product.high (Product.full hx hy)
  case ashr w => exact Shift.word w hx hy
  case lanes op w =>
    unfold WordVal Eval
    rw [Expr.eval,hx,hy]
    simp [Packed.invoke,intWord_nat,IR.Bin.eval]
  case shl => exact (eval_binary .shl hx (eval_masked hy)).trans (shl a b)
  case shr => exact (eval_binary .shr hx (eval_masked hy)).trans (shr a b)
  all_goals refine (eval_binary _ hx hy).trans ?_
  case add => exact add a b
  case sub => exact sub a b
  case mul => exact mul a b
  case band => exact band a b
  case bor => exact bor a b
  case xor => exact xor a b

theorem binary_exact (f : Bin) (hx : WordVal get x a) (hy : WordVal get y b) :
    ∃ t, Eval get (ScalarC.Workers.wordBinary f x y) t (f.eval a b).toNat := by
  exact ⟨.u64,binary_u64 f hx hy⟩

end ViveProofs.Renderer.Words
