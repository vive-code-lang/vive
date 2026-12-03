-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shift.Portable

/-! Run either body after reading its full C definition. The lemma
    used to inline the call applies to all argument values and all
    four widths. The native body relies on representation-preserving
    memcpy and arithmetic right shift of a negative signed integer. -/
namespace ViveProofs.Renderer.Shift
open Vive.Core.IR
open Vive.C.Scalar
open SignedShift (unsigned signed load arguments expected Implementation Function Matches)
open Header (environment)
variable {w : WordWidth} {n m : Int}

private abbrev values (w : WordWidth) (n m : Int) :=
  ("k",Number.mk .u32 (distance w m)) :: arguments w n m

private theorem arg : Input w (environment (values w n m)) n := rfl

private theorem byVal : By (environment (values w n m)) (distance w m) := rfl

private theorem portable :
    ∃ t, (expected w false).body.eval w (values w n m) = some ⟨t,(result w n m).val⟩ := by
  have x := arg (w := w) (n := n) (m := m)
  have y := byVal (w := w) (n := n) (m := m)
  have test := positive x
  have h := distance_lt w m
  simp only [expected,Bool.false_eq_true,↓reduceIte,Implementation.eval,test,bind,Option.bind]
  by_cases ok : Nonneg w n
  · simp only [ok,decide_true,truth,↓reduceIte,show (1:Int) ≠ 0 by decide]
    exact ⟨_,yes x y h ok⟩
  · simp only [ok,decide_false,truth,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,no x y h ok⟩

private theorem native :
    ∃ t, (expected w true).body.eval w (values w n m) = some ⟨t,(result w n m).val⟩ := by
  let vs := ("value",converted (signed w) n) :: values w n m
  have x : Eval (environment vs) (load "value") (signed w) (value w n) := rfl
  have y : By (environment vs) (distance w m) := rfl
  have cp : (values w n m).lookup "bits" = some (converted (unsigned w) n) := rfl
  simp only [expected,↓reduceIte,Implementation.eval,cp,bind,Option.bind,converted,reinterpret]
  exact ⟨_,(eval_binary .shr x y).trans (right (distance_lt w m) true _)⟩

theorem helper (fast : Bool) (w : WordWidth) (x y : Int) :
    (expected w fast).apply w x y = some (result w x y) := by
  have amount : (load "amount").eval (environment (arguments w x y)) = some (converted .u64 y) := rfl
  have mask : (expected w fast).masked.eval (environment (arguments w x y)) = some ⟨.u32,distance w y⟩ :=
    count w amount
  have body : ∃ t, (expected w fast).body.eval w (values w x y) = some ⟨t,(result w x y).val⟩ := by
    cases fast
    · exact portable
    · exact native
  obtain ⟨t,out⟩ := body
  simp only [Function.apply,mask,bind,pure,Option.bind,converted,convert_id (small (distance_lt w y)).1]
  rw [out]
  simp only [convert_id (result_fit ..)]
  rfl

theorem parsed (matches_ : Matches name w text) (fast : Bool) :
    SignedShift.Parser.read fast name w text = some (expected w fast) := by
  cases fast
  · exact matches_.2
  · exact matches_.1

/-- Inlining at a call site is exactly evaluation of the parsed
    declaration after conversion of both evaluated arguments. -/
theorem inlined (valid : Matches name w text) (fast : Bool) (x y : Expr) (get : Lookup) (hs : Helpers) :
    (SignedShift.call w x y).eval get hs = (do
      let fn ← SignedShift.Parser.read fast name w text
      let a ← x.eval get hs
      let b ← y.eval get hs
      fn.apply w a.val b.val) := by
  rw [parsed valid fast]
  cases hx : x.eval get hs with
  | none => simp [SignedShift.call,Expr.eval,hx]
  | some a =>
    cases hy : y.eval get hs with
    | none => simp [SignedShift.call,SignedShift.count,Expr.eval,hx,hy]
    | some b => simp [hx,hy,call w hx hy,helper]

end ViveProofs.Renderer.Shift
