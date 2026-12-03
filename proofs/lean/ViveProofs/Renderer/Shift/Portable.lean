-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.SignedShift
import ViveProofs.Renderer.Shift.Value

/-! The portable implementation forms a nonnegative magnitude in
    both branches. On the negative branch it shifts the complement
    and reconstructs the signed result by subtracting from -1. -/
namespace ViveProofs.Renderer.Shift
open Vive.Core Vive.Core.IR
open Vive.C.Scalar
open SignedShift (unsigned signed load)
variable {w : WordWidth} {n : Int} {k : Nat} {get : Lookup}

abbrev bits (w : WordWidth) (n : Int) := (unsigned w).convert n
abbrev value (w : WordWidth) (n : Int) := (signed w).convert n
abbrev Nonneg (w : WordWidth) (n : Int) := bits w n ≤ (signed w).upper
abbrev Input (w : WordWidth) (get : Lookup) (n : Int) := Eval get (load "bits") (unsigned w) (bits w n)
abbrev By (get : Lookup) (k : Nat) := Eval get (load "k") .u32 k

local macro "expand_width " w:ident : tactic => `(tactic|
  (cases $w:ident <;> simp [bits,value,Nonneg,unsigned,signed,CType.convert,CType.signed,CType.bits,
    CType.promote,CType.Fits,CType.upper,CType.lower,IntRep.bits,WordWidth.bits] at * <;> omega))

private theorem nonneg (h : Nonneg w n) : bits w n = value w n := by expand_width w

private theorem magnitude (neg : ¬ Nonneg w n) : value w n < 0 ∧ (signed w).Fits (-1 - value w n) := by
  expand_width w

private theorem complement (neg : ¬ Nonneg w n) :
    (unsigned w).convert ((unsigned w).promote.convert (-(bits w n)-1)) = -1 - value w n := by expand_width w

private theorem reverse (neg : n < 0) (k : Nat) : -1 - ((-1 - n) >>> k) = n >>> k := by
  cases n with
  | ofNat m => change (m : Int) < 0 at neg; omega
  | negSucc m =>
    have pos : -1 - Int.negSucc m = (m : Int) := by omega
    rw [pos]
    change -1 - (↑(m >>> k) : Int) = Int.negSucc (m >>> k)
    omega

private theorem limit (w : WordWidth) :
    Eval get (SignedShift.limit w) (if w == .u64 then .i64 else .int) (signed w).upper := by
  cases w <;> rfl

theorem positive (x : Input w get n) :
    (SignedShift.positive w).eval get = some (truth (decide (Nonneg w n))) := by
  unfold SignedShift.positive
  rw [eval_binary .le x (limit w)]
  let t := (unsigned w).common (if w == .u64 then .i64 else .int)
  have fit : t.Fits (bits w n) := by
    have eq : t = (unsigned w).promote := by cases w <;> rfl
    rw [eq]
    exact fits_promote (convert_range ..)
  have hi : t.Fits (signed w).upper := by cases w <;> decide
  change some (truth (t.convert (bits w n) ≤ t.convert (signed w).upper)) = _
  rw [convert_id fit,convert_id hi]

theorem yes (x : Input w get n) (y : By get k) (h : k < w.bits) (pos : Nonneg w n) :
    Eval get (SignedShift.shifted w (load "bits")) (signed w) (value w n >>> k) := by
  have shift := (eval_binary .shr x y).trans (right h false _)
  rw [nonneg pos] at shift
  exact eval_cast_eq shift (range (convert_range ..))

private theorem sub (fit : (signed w).Fits n) (after : (signed w).Fits (-1 - n)) :
    binary .sub ⟨.int,-1⟩ ⟨signed w,n⟩ = some ⟨(signed w).promote,-1 - n⟩ := by
  have common : CType.int.common (signed w) = (signed w).promote := by cases w <;> rfl
  have one : (signed w).promote.Fits (-1) := by cases w <;> decide
  change arithmetic _ ((CType.int.common (signed w)).convert (-1) - (CType.int.common (signed w)).convert n) = _
  rw [common,convert_id one,convert_id (fits_promote fit)]
  have safe := fits_promote after
  simp [arithmetic,safe,converted,convert_id safe]

theorem no (x : Input w get n) (y : By get k) (h : k < w.bits) (neg : ¬ Nonneg w n) :
    Eval get (SignedShift.negative w) (signed w).promote (value w n >>> k) := by
  have inv : Eval get (SignedShift.invert w) (unsigned w) (-1 - value w n) := by
    unfold SignedShift.invert Eval
    rw [Expr.eval,Expr.eval,x]
    change some (Number.mk _ ((unsigned w).convert ((unsigned w).promote.convert (-(bits w n)-1)))) = _
    rw [complement neg]
  have shifted := (eval_binary .shr inv y).trans (right h false _)
  obtain ⟨lt,mag⟩ := magnitude neg
  have fit := range (k := k) mag
  have suf : Eval get (SignedShift.shifted w (SignedShift.invert w)) (signed w) ((-1-value w n) >>> k) :=
    eval_cast_eq shifted fit
  have one : Eval get (.unary .negate (.literal .int 1)) .int (-1) := rfl
  have after : (signed w).Fits (-1 - ((-1 - value w n) >>> k)) := by
    rw [reverse lt]
    exact range (convert_range ..)
  have eq := (eval_binary .sub one suf).trans (sub fit after)
  rw [reverse lt] at eq
  exact eq

end ViveProofs.Renderer.Shift
