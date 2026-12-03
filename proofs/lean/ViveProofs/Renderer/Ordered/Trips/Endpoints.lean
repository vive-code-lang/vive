-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Trips.Crossing

/-! Translate both endpoint checks into the room for whole strides.
    A representable terminal counter also bounds the total lap count. -/
namespace ViveProofs.Renderer.Ordered.Trips
open Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Trips
open Vive.Core.Loops.Counting
variable {p : CountParams} {start first limit k : UInt64}

def bit (b : Bool) : Nat := if b then 1 else 0

def ends (start first : UInt64) (p : CountParams) (j n : Nat) : Prop :=
  n = j + bit p.post ∧ inWord ((first.toNat:Int) + j * stride p) ∧ inWord ((start.toNat:Int) + n * stride p)

def capacity (p : CountParams) (a : UInt64) := Vive.C.Scalar.Ordered.Runtime.room p.down a / p.step

theorem position (nz : p.step ≠ 0) (a : UInt64) (n : Nat) :
    inWord ((a.toNat:Int) + n * stride p) = true ↔ n ≤ (capacity p a).toNat := by
  rw [capacity,UInt64.toNat_div,Nat.le_div_iff_mul_le (positive nz),Runtime.fits]
  simp only [inWord,Bool.and_eq_true,decide_eq_true_eq,Runtime.move,stride,Runtime.signed]
  cases p.down <;> simp only [Bool.false_eq_true,↓reduceIte,Int.mul_neg,Int.natCast_mul] <;> rfl

theorem fitsCount (nz : p.step ≠ 0) (ok : ends start first p j n) : j < 2^64 :=
  Nat.lt_of_le_of_lt ((position nz first j).mp ok.2.1) (capacity p first).toNat_lt

private theorem overflow (k : UInt64) (post : Bool) :
    (post && k == Forward.maximum) = true ↔ 2^64 ≤ k.toNat + bit post := by
  have := k.toNat_lt
  have := Runtime.maximum
  cases post <;> simp only [Bool.true_and,Bool.false_and,Bool.false_eq_true,beq_iff_eq,←UInt64.toNat_inj,bit,↓reduceIte,false_iff] <;> omega

private theorem counted (h : k.toNat + bit post < 2^64) : (total k post).toNat = k.toNat + bit post := by
  cases post
  · rfl
  · change (k+1).toNat = k.toNat+1
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt h

theorem finished (nz : p.step ≠ 0) :
    admitted (Vive.C.Scalar.Ordered.Trips.finish start first p k) = some n ↔ ends start first p k.toNat n := by
  simp only [ends,position nz,Vive.C.Scalar.Ordered.Trips.finish,published,Bool.or_eq_true,
    decide_eq_true_eq,UInt64.lt_iff_toNat_lt,overflow]
  let a := capacity p first
  let b := capacity p start
  let c := total k p.post
  change admitted (if a.toNat < k.toNat ∨ 2^64 ≤ k.toNat + bit p.post then ⟨false,none⟩ else ⟨c ≤ b,some c⟩) = some n ↔
    n = k.toNat + bit p.post ∧ k.toNat ≤ a.toNat ∧ n ≤ b.toNat
  have bound := b.toNat_lt
  split
  · simp only [admitted,Bool.false_eq_true,↓reduceIte,reduceCtorEq,false_iff]
    omega
  · have val : c.toNat = k.toNat + bit p.post := counted (by omega)
    simp [admitted,UInt64.le_iff_toNat_le,val]
    omega

end ViveProofs.Renderer.Ordered.Trips
