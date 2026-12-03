-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Workers.WordStorage
import Vive.Core.WordProductBounds
import Vive.C.Scalar.WordProduct

/-! The mathematical product fits in the unsigned 128-bit intermediate.
Both field projections are defined for every pair of word inputs. -/
namespace ViveProofs.Renderer.Product
open Vive.Core Vive.C.Scalar Renderer.Workers
variable {get : Lookup} {prod : Expr} {a b : UInt64}

abbrev amount (a b : UInt64) := a.toNat * b.toNat
abbrev upper (a b : UInt64) := (.mulHi : Bin).eval a b
abbrev small (a : UInt64) : Number := ⟨.u64,a.toNat⟩
abbrev big (n : Nat) : Number := ⟨.uwide,n⟩

theorem bound (a b : UInt64) : amount a b < 2^128 := by
  change a.toNat * b.toNat < 2^64 * 2^64
  exact Nat.mul_lt_mul_of_lt_of_le (UInt64.toNat_lt a) (Nat.le_of_lt (UInt64.toNat_lt b)) (by decide)

theorem fits {n : Nat} (h : n < 2^128) : CType.uwide.Fits n := by
  change 0 ≤ (n : Int) ∧ (n : Int) ≤ 2^128-1
  omega

theorem input (x : UInt64) : CType.uwide.Fits x.toNat :=
  fits (Nat.lt_trans (UInt64.toNat_lt x) (by decide))

theorem times (a b : UInt64) : binary .mul (big a.toNat) (small b) = some (big (amount a b)) := by
  change arithmetic .uwide (CType.uwide.convert a.toNat * CType.uwide.convert b.toNat) = _
  rw [convert_id (input a),convert_id (input b)]
  change some (converted .uwide (amount a b)) = _
  simp only [converted,convert_id (fits (bound a b))]

theorem full (left : WordVal get x a) (right : WordVal get y b) :
    Eval get (WordProduct.full x y) .uwide (amount a b) :=
  (eval_binary .mul (eval_cast_eq (eval_cast_eq (dst := .u64) left (word_range a)) (input a))
    (eval_cast_eq (dst := .u64) right (word_range b))).trans (times a b)

private theorem shifted (n : Nat) : binary .shr (big n) ⟨.int,64⟩ = some (big (n / 2^64)) := by
  change some (Number.mk .uwide ((n : Int) >>> 64)) = _
  simp only [Int.natCast_shiftRight,Nat.shiftRight_eq_div_pow]

theorem quotient (a b : UInt64) : (upper a b).toNat = amount a b / 2^64 := by
  have max := bound a b
  have fit : amount a b / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr max
  exact UInt64.toNat_ofNat_of_lt' fit

theorem high (read : Eval get prod .uwide (amount a b)) : WordVal get (WordProduct.high prod) (upper a b) := by
  have value : Eval get (.binary .shr prod (.literal .int 64)) .uwide (upper a b).toNat := by
    rw [quotient]
    exact (eval_binary .shr read (show Eval get (.literal .int 64) .int 64 from rfl)).trans (shifted (amount a b))
  exact eval_cast_eq value (word_range _)

theorem low (read : Eval get prod .uwide (amount a b)) : WordVal get (WordProduct.low prod) (a*b) := by
  have cast := eval_cast read .u64
  change Eval get _ .u64 ((amount a b : Int) % 2^64) at cast
  simpa [WordVal,WordProduct.low,UInt64.toNat_mul] using cast

end ViveProofs.Renderer.Product
