-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Runtime.Expressions
import ViveProofs.Renderer.ExpressionTypes

/-! The actual offset helper checks the space in the selected
    direction, then writes the shifted word. Failure performs no
    write to the caller's destination. -/
namespace ViveProofs.Renderer.Ordered
open Vive.C.Scalar Vive.C.Scalar.Ordered
open Vive.C.Views.Runtime (Body Bindings lookup number)
open Renderer.Views.Runtime (TestAt)
variable {get : Lookup} {e x y : Expr} {a b : UInt64}

theorem WordInput.plus (hx : WordInput get x a) (hy : WordInput get y b) :
    WordInput get (.binary .add x y) (a+b) := by
  constructor
  · rw [Expr.type,hx.1,hy.1]; rfl
  · exact (eval_binary .add hx.2 hy.2).trans (Words.add a b)

theorem WordInput.product (hx : WordInput get x a) (hy : WordInput get y b) :
    WordInput get (.binary .mul x y) (a*b) := by
  constructor
  · rw [Expr.type,hx.1,hy.1]; rfl
  · exact (eval_binary .mul hx.2 hy.2).trans (Words.mul a b)

theorem select (flag : e.eval get = some (truth bit)) (hx : WordInput get x a) (hy : WordInput get y b) :
    WordInput get (.cond e x y) (if bit then a else b) := by
  constructor
  · rw [Expr.type,hx.1,hy.1]; rfl
  · have ok := Renderer.choose flag hx.2 hy.2
    change Eval get _ .u64 (CType.u64.convert _) at ok
    cases bit <;> simpa [Workers.WordVal,Workers.word_cast] using ok

namespace Runtime
open Vive.C.Scalar.Ordered.Runtime

theorem shifted (base : UInt64) (negative : Bool) (delta : UInt64) :
    Body.result "value" (offsetArgs base negative delta) Expected.offset =
      some (.fromCount (shift? base negative delta)) := by
  let get := lookup (offsetArgs base negative delta)
  let neg := Expected.variable_ "negative"
  let x := Expected.variable_ "base"
  let y := Expected.variable_ "offset"
  have sign : neg.eval get = some (truth negative) := flag rfl
  have a : WordInput get x base := read rfl
  have b : WordInput get y delta := read rfl
  have free_ : WordInput get (Expected.space neg x) (Vive.C.Scalar.Ordered.Runtime.room negative base) := select sign a ((WordInput.literal Forward.maximum).minus a)
  have checked := more b free_
  have moved := select sign (a.minus b) (a.plus b)
  unfold Expected.offset shift?
  rw [branch checked,failed,bind moved.2,success,resultWord_bind]
  by_cases h : Vive.C.Scalar.Ordered.Runtime.room negative base < delta <;> simp [h,Outcome.fromCount]
  rfl

end Runtime
end ViveProofs.Renderer.Ordered
