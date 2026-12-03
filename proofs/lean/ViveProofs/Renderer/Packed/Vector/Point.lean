-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Packed.Vector.Expr

/-! Elementwise vector expressions. Both arms of a saturating
    selection are evaluated at the original vector width, including
    the wrapping result on the arm the mask discards. -/
namespace ViveProofs.Renderer.Packed.SIMD
open Vive.Core.IR
open Vive.C.Scalar
open Vive.C.Scalar.Packed
open Vive.C.Scalar.Packed.Vector (Context)
open Arithmetic.Packed (term field_lt)
variable {w : LaneWidth} {ctx : Context} {a b i : Nat}

private theorem add_sat (x : Elem w ctx (load "x") a) (y : Elem w ctx (load "y") b) (ha : Fits w a) :
    Elem w ctx (Vector.saturate w) (min (base w-1) (a+b)) := by
  have cap : Fits w (base w-1) := by unfold Fits; have h : 0 < base w := Nat.two_pow_pos _; omega
  have space := subtract limit x cap (by unfold Fits at ha; omega)
  have flag := lt space y
  have result := select flag limit (add x y).field
  have choice : (if decide (base w-1-a < b) then base w-1 else (a+b)%base w) = min (base w-1) (a+b) := by
    unfold Fits at ha
    simp only [decide_eq_true_eq]
    split
    · omega
    · rw [Nat.mod_eq_of_lt (show a+b < base w by omega)]
      omega
  rw [choice] at result
  exact result

private theorem sub_sat (x : Elem w ctx (load "x") a) (y : Elem w ctx (load "y") b) (ha : Fits w a) :
    Elem w ctx (expr .subSat w) (a-b) := by
  have value := select (lt x y) zero (sub x.field y).field
  have eq : (if decide (a < b) then 0 else (base w+a-b)%base w) = a-b := by
    by_cases pos : a<b
    · simp [pos,Nat.sub_eq_zero_of_le (Nat.le_of_lt pos)]
    have h : b ≤ a := by omega
    simp [pos,Nat.add_sub_assoc h,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]
  rw [eq] at value
  exact value

private theorem extremes (x : Elem w ctx (load "x") a) (y : Elem w ctx (load "y") b) :
    Elem w ctx (expr .min w) (min a b) ∧ Elem w ctx (expr .max w) (max a b) := by
  have a1 := select (lt x y) x.field y.field
  have a2 := select (lt x y) y.field x.field
  have lo : (if decide (a<b) then a else b) = min a b := by simp only [decide_eq_true_eq]; split <;> omega
  have hi : (if decide (a<b) then b else a) = max a b := by simp only [decide_eq_true_eq]; split <;> omega
  rw [lo] at a1
  rw [hi] at a2
  exact ⟨a1,a2⟩

private theorem means (x : Elem w ctx (load "x") a) (y : Elem w ctx (load "y") b) (ha : Fits w a) (hb : Fits w b) :
    Elem w ctx (expr .avg w) ((a+b)/2) ∧ Elem w ctx (expr .avgUp w) ((a+b+1)/2) := by
  have mid := shr (xor x y) one (by cases w <;> decide)
  simp only [Nat.pow_one] at mid
  have lower := add (band x y) mid
  have fit : (a+b)/2 < base w := by unfold Fits at ha hb; omega
  rw [Arithmetic.Packed.mean_floor,Nat.mod_eq_of_lt fit] at lower
  have bit := Arithmetic.Packed.decompose a b
  have upper := subtract (bor x y).field mid (Nat.or_lt_two_pow ha hb) (by omega)
  rw [Arithmetic.Packed.mean_ceil] at upper
  exact ⟨lower,upper⟩

section
variable {op : LaneOp} {a b : UInt64} {s : Sources}

private abbrev env (s : Sources) (w : LaneWidth) (a b : UInt64) (i : Nat) := Vector.inputs s w a b i
private abbrev scalars (a b : UInt64) := Header.environment [("a",number a),("b",number b)]

private theorem splat (w : LaneWidth) (a b : UInt64) (i : Nat) :
    Field w (env s w a b i) (expr .splat w) (term .splat w.bits a.toNat b.toNat i) := by
  have fixed : ScalarExpr (env s w a b i) (scalars a b) (expr .splat w) := .cast (.name rfl)
  have value := narrow w (show U (scalars a b) (load "a") a.toNat from rfl)
  have eq : term .splat w.bits a.toNat b.toNat i = a.toNat % base w := by simp [term,Arithmetic.Packed.field]
  rw [eq]
  exact broadcast fixed value (Nat.mod_lt _ (Nat.two_pow_pos _))

private theorem amount (w : LaneWidth) (a b : UInt64) (i : Nat) :
    Field w (env s w a b i) (distance w) (b.toNat%w.bits) := by
  have fixed : ScalarExpr (env s w a b i) (scalars a b) (distance w) := .cast (.binary (.name rfl) .literal)
  have value := shift_count w (show U (scalars a b) (load "b") b.toNat from rfl) b.toNat_lt
  exact broadcast fixed value (Nat.lt_of_lt_of_le (count_lt w _) (by cases w <;> decide))

theorem element (e : Expr) (h : Vector.operation op w = .element e) (a b : UInt64) (i : Nat) :
    Field w (env (Vector.reads op) w a b i) e (term op w.bits a.toNat b.toNat i) := by
  let all := env .both w a b i
  have x : Elem w all (load "x") (part w a.toNat i) := rfl
  have y : Elem w all (load "y") (part w b.toNat i) := rfl
  have fit : Fits w (part w a.toNat i) := field_lt ..
  have ok : Fits w (part w b.toNat i) := field_lt ..
  have val : Elem w (env .left w a b i) (load "x") (part w a.toNat i) := rfl
  obtain ⟨lo,hi⟩ := extremes x y
  have shift_ := amount (s := .left) w a b i
  have k := count_lt w b.toNat
  cases op <;> simp only [Vector.operation,Vector.Operation.element.injEq] at h <;> first | contradiction | subst e
  case add => exact (add x y).field
  case sub => exact (sub x.field y).field
  case mul => exact (mul x y).field
  case addSat => exact (add_sat x y fit).field
  case subSat => exact (sub_sat x y fit).field
  case min => exact lo.field
  case max => exact hi.field
  case absdiff => exact (subtract hi.field lo (by unfold Fits at *; omega) (by omega)).field
  case avg => exact (means x y fit ok).1.field
  case avgUp => exact (means x y fit ok).2.field
  case shl => exact (shl val shift_ k).field
  case shr => exact (shr val shift_ k).field
  case splat => exact splat w a b i

end
end ViveProofs.Renderer.Packed.SIMD
