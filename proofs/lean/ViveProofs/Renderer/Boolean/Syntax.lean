-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Boolean
import ViveProofs.Renderer.IntegerSource.Block

/-! Universal C readback for assignments and conversions of a
    logical boolean in an arbitrary surrounding worker. -/
namespace ViveProofs.Renderer.Boolean
open Vive.Core

open Native
open ScalarC.Boolean (Form supported value)
open IntegerSource (Code Captured)
open Operands (Simple)
open Vive.C (label go)
open Vive.C.Scalar (Token Expr)

private theorem literal (b : Bool) : Simple (toString b) (.literal .int (value b)) := by
  refine ⟨[.name (toString b)],?_,by simp,?_,?_⟩
  · cases b <;> exact Lexer.tokenize_iff.mp rfl
  · intro id_ eq
    cases Token.name.inj (Option.some.inj eq)
    cases b <;> rfl
  intro k tail room after
  cases k with
  | zero => contradiction
  | succ k =>
    change Vive.C.Scalar.Parser.head (.count (k+1)) {} (.name (toString b) :: tail) = _
    rw [Operands.bare after.1]
    cases b <;> rfl

theorem expression (e : Emitter) (form : supported op) :
    ∃ rhs ty, Form (ScalarC.homes e).place op rhs ty ∧ Simple (scalarExpression e.place e.arg op) rhs := by
  cases op <;> simp [supported] at form
  case boolSet b => exact ⟨_,_,.literal b,literal b⟩
  case boolXor i j =>
    obtain ⟨_,_,a,h⟩ := Operands.place_present e i
    obtain ⟨_,_,b,k⟩ := Operands.place_present e j
    refine ⟨_,_,.xor h k,?_⟩
    change Simple ("(" ++ e.place i ++ " != " ++ e.place j ++ ")") _
    simpa only [String.append_assoc] using (a.simple.binary b.simple "!=" 7 (.binary .ne)).group (by decide)
  case wordOfBool i =>
    obtain ⟨_,_,a,h⟩ := Operands.place_present e i
    refine ⟨_,_,.widen h,?_⟩
    exact IntegerSource.promoted a.simple

variable {e : Emitter} {op : ScalarInstr} {dst pc yes no : Nat}

private theorem emitted (form : supported op) :
    Instructions.emitOp e plans pc (.scalar dst op) yes no mode gate narrow =
      .ok (Vive.C.Statement.text (e.place dst ++ " = " ++ scalarExpression e.place e.arg op ++ ";") ++ " " ++ go yes) := by
  cases op <;> simp [supported] at form <;> rfl

/-- All three kinds of boolean assignment reparse to the
    corresponding scalar expression followed by one success jump. -/
theorem issued (form : supported op) :
    ∃ stmt p rhs ty, Instructions.emitOp e plans pc (.scalar dst op) yes no mode gate narrow = .ok stmt ∧
      (ScalarC.homes e).place dst = some p ∧ Form (ScalarC.homes e).place op rhs ty ∧
      ∀ uses, Captured (Statement.plain uses stmt) (ScalarC.Plain.block p rhs (label yes)) := by
  obtain ⟨_,_,dst_,out⟩ := Operands.place_present e dst
  obtain ⟨rhs,ty,shape,text⟩ := expression e form
  have code := (Code.assign dst_.simple (text.power 1) (by decide)).finish yes
  refine ⟨_,_,rhs,ty,emitted form,out,shape,fun uses => ?_⟩
  simpa only [Statement.append,Statement.append_text,Statement.text,Statement.jump,go,IntegerSource.jump,
    ScalarC.Plain.block,String.append_assoc] using code

end ViveProofs.Renderer.Boolean
