-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Algebra
import Vive.Core.LowWordPlan

/-! The unsigned C operators on 32-bit values commute with discarding
    the high bits of full words. A small mask also constrains the result. -/
namespace ViveProofs.Renderer.Words.LowBits
open Vive.Core Native Vive.C.Scalar
open ScalarC.Workers (small wordBinary)
variable {get : Lookup} {a b : UInt64} {x y : Expr}

abbrev number (n : UInt32) : Number := ⟨.u32,n.toNat⟩
abbrev Reads (get : Lookup) (x : Expr) (a : UInt64) := x.eval get = some (number a.toUInt32)

theorem convert (a : UInt64) : CType.u32.convert a.toNat = a.toUInt32.toNat := by
  change (a.toNat : Int) % 2^32 = _
  simp

theorem cast (val : Eval get x ty a.toNat) : Reads get (small x) a := by
  unfold Reads small
  rw [Expr.eval,val]
  simp [converted,number,convert]

private theorem fit (a : UInt32) : CType.u32.Fits a.toNat := by
  have := a.toNat_lt
  change 0 ≤ (a.toNat : Int) ∧ (a.toNat : Int) ≤ 4294967295
  omega

private theorem exact32 (a : UInt32) : CType.u32.convert a.toNat = a.toNat := convert_id (fit a)

private theorem pattern (a : UInt32) : CType.u32.pattern a.toNat = a.toNat := by
  change (CType.u32.convert a.toNat).toNat = _
  rw [exact32]; rfl

private theorem add (x y : UInt32) : binary .add (number x) (number y) = some (number (x+y)) := by
  change some (converted .u32 (CType.u32.convert x.toNat + CType.u32.convert y.toNat)) = _
  rw [exact32,exact32]
  change some (Number.mk .u32 ((_ + _) % 2^32)) = _
  simp [number,UInt32.toNat_add]

private theorem sub (x y : UInt32) : binary .sub (number x) (number y) = some (number (x-y)) := by
  change some (converted .u32 (CType.u32.convert x.toNat - CType.u32.convert y.toNat)) = _
  rw [exact32,exact32]
  change some (Number.mk .u32 ((_ - _) % 2^32)) = _
  simp [number,UInt32.toNat_sub]
  have limit := y.toNat_lt
  omega

private theorem mul (x y : UInt32) : binary .mul (number x) (number y) = some (number (x*y)) := by
  change some (converted .u32 (CType.u32.convert x.toNat * CType.u32.convert y.toNat)) = _
  rw [exact32,exact32]
  change some (Number.mk .u32 ((_ * _) % 2^32)) = _
  simp [number,UInt32.toNat_mul]

private theorem bitwise {x y z : UInt32} (f : Nat → Nat → Nat) (eq : f x.toNat y.toNat = z.toNat) :
    some (converted .u32 (f (CType.u32.pattern (CType.u32.convert x.toNat))
                            (CType.u32.pattern (CType.u32.convert y.toNat)))) = some (number z) := by
  rw [exact32,exact32,pattern,pattern,eq]
  simp only [converted,exact32]

theorem band (x y : UInt32) : binary .band (number x) (number y) = some (number (x &&& y)) :=
  bitwise (· &&& ·) (UInt32.toNat_and x y).symm

private theorem bor (x y : UInt32) : binary .bor (number x) (number y) = some (number (x ||| y)) :=
  bitwise (· ||| ·) (UInt32.toNat_or x y).symm

private theorem xor (x y : UInt32) : binary .xor (number x) (number y) = some (number (x ^^^ y)) :=
  bitwise (· ^^^ ·) (UInt32.toNat_xor x y).symm

theorem modular (hx : Reads get x a) (hy : Reads get y b)
    (accepted : LowWord.modular op) (target : wordBinary op x y = some e) :
    Reads get e (op.eval a b) := by
  cases op <;> try contradiction
  all_goals
    cases Option.some.inj target
    unfold Reads
    rw [Expr.eval,hx,hy]
    simp only [IR.Bin.eval]
    simp [add,sub,mul,band,bor,xor]

theorem bounded_mask (fit : a.toNat < 2^32 ∨ b.toNat < 2^32) : (a &&& b).toNat < 2^32 := by
  rw [UInt64.toNat_and]
  rcases fit with l | r
  · exact Nat.lt_of_le_of_lt Nat.and_le_left l
  · exact Nat.lt_of_le_of_lt Nat.and_le_right r

theorem full (v : Reads get x a) (fit : a.toNat < 2^32) : Eval get x .u32 a.toNat := by
  unfold Reads number at v
  rwa [UInt64.toNat_toUInt32,Nat.mod_eq_of_lt fit] at v

theorem mask (left : Eval get x t a.toNat) (right : Eval get y u b.toNat)
    (bound : a.toNat < 2^32 ∨ b.toNat < 2^32) :
    Eval get (.binary .band (small x) (small y)) .u32 (a &&& b).toNat :=
  full (modular (op := .band) (cast left) (cast right) rfl rfl) (bounded_mask bound)

end ViveProofs.Renderer.Words.LowBits
