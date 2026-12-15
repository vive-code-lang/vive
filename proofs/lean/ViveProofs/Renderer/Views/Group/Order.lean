-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Order
import ViveProofs.Renderer.Views.Active
import ViveProofs.Renderer.ExpressionTypes

/-! The C dispatch evaluates its scoped count once on live operands
    without changing any worker slot or byte. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open Workers (WordVal)
open C.Scalar (Expr Lookup)

theorem estimate_value {limit cursor : Expr} {get : Lookup} (hi : WordVal get limit n) (lo : WordVal get cursor i) :
    WordVal get (estimate limit cursor) (if i.toNat < n.toNat then n-i else 0) := by
  have gt := (eval_binary .gt hi lo).trans (Words.gt n i)
  have sub := (eval_binary .sub hi lo).trans (Words.sub n i)
  have zero := eval_literal (get := get) (n := 0) (t := .int) (by decide)
  have sel := Renderer.choose gt sub zero
  change Eval get _ .u64 (C.Scalar.CType.u64.convert _) at sel
  by_cases lt : i.toNat < n.toNat <;> simpa [estimate,WordVal,lt,Workers.word_cast] using sel

end ViveProofs.Renderer.Views.Group
