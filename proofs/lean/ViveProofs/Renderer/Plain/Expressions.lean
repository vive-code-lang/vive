-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Plain
import ViveProofs.Renderer.IntegerSource.Expressions

/-! Typed expression readback for every unconditional integer form. -/
namespace ViveProofs.Renderer.Plain
open Vive.Core

open Native
open Operands (Simple Phrase)
open Vive.C (label go)
open Vive.C.Scalar (Expr)
open Vive.C.Scalar.Parser (Scope)
open ScalarC.Plain (expression?)
open IntegerSource (casted promoted right count type_name type_checked)

theorem selected (op : IntOp) (x y : Expr) : (expression? op x y).isSome = !op.fn.checked := by
  obtain ⟨fn,src,dst⟩ := op
  cases fn <;> rfl

variable {ctx : Scope}

private theorem converted (r : IntRep) (h : Phrase power src x ctx) (strong : 1 ≤ power) :
    Simple (Integer.cast r src) (.cast (.fixed r) x) ctx := by
  simpa only [Integer.cast,String.append_assoc] using ((h.group strong).convert (type_name r) (type_checked r)).group

private theorem text_string (s : String) : toString s = s := rfl

/-- Type conversions and grouping in the physical text reconstruct
    exactly the selected scalar expression tree. -/
theorem expression (x_ : Simple sx x ctx) (y_ : Simple sy y ctx) (sel : expression? op x y = some rhs) :
    Simple (Integer.expression op sx sy) rhs ctx := by
  obtain ⟨fn,r,d⟩ := op
  have a := casted r x_
  have b := casted (IntOp.mk fn r d).rightRep y_
  let rep := Integer.wrapRep d.rep
  have u := a.convert (type_name rep) (type_checked rep)
  have v := b.convert (type_name rep) (type_checked rep)
  have bound : r.bits - 1 < 2^31 := by have := (bits_bound r).1; omega
  cases fn <;> simp only [expression?,Option.some.injEq] at sel <;> first | subst rhs | contradiction
  all_goals simp only [Integer.expression,text_string,String.append_empty]
  case set | bits => exact casted d.rep a
  case wrapAdd => exact converted d.rep (u.binary v "+" 10 (.binary .add)) (by decide)
  case wrapSub => exact converted d.rep (u.binary v "-" 10 (.binary .sub)) (by decide)
  case wrapMul => exact converted d.rep (u.binary v "*" 11 (.binary .mul)) (by decide)
  case shl => exact converted d.rep ((promoted a).binary (count b _ bound) "<<" 9 (.binary .shl)) (by decide)
  case shr => exact right a b _ bound
  case band => simpa only [String.append_assoc] using (a.binary b "&" 6 (.binary .band)).group (by decide)
  case bor => simpa only [String.append_assoc] using (a.binary b "|" 4 (.binary .bor)).group (by decide)
  case xor => simpa only [String.append_assoc] using (a.binary b "^" 5 (.binary .xor)).group (by decide)
  case eq => simpa only [String.append_assoc] using (a.binary b "==" 7 (.binary .eq)).group (by decide)
  case lt => simpa only [String.append_assoc] using (a.binary b "<" 8 (.binary .lt)).group (by decide)
  case le => simpa only [String.append_assoc] using (a.binary b "<=" 8 (.binary .le)).group (by decide)

end ViveProofs.Renderer.Plain
