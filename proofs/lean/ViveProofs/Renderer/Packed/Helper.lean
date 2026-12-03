-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Packed
import ViveProofs.Renderer.Packed.Vector.Result

/-! Execute a whole supplied helper after either outcome of its
    preprocessor directive. -/
namespace ViveProofs.Renderer.Packed
open Vive.C.Scalar.Packed (Matches execute number)

theorem run (checked : Matches name op w text) (vector : Bool) (a b : UInt64) :
    execute vector name w text a b = some (number (op.eval w a b)) := by
  cases vector
  · exact inspected checked.1 a b
  · exact SIMD.inspected checked.2 a b

theorem meaning (checked : Matches name op w text) (vector : Bool) (a b : UInt64) :
    execute vector name w text a b = some (num (Arithmetic.Packed.meaning op w a.toNat b.toNat)) := by
  rw [run checked, ← Arithmetic.Packed.eval_eq]

open Vive.C.Scalar (Expr Lookup)
variable {get : Lookup}
open Vive.Core (intWord)

theorem inlined (checked : Matches name op w text) (vector : Bool) (x y : Expr) :
    (Expr.wordLanes op w x y).eval get hs = (do
      let a ← x.eval get hs
      let b ← y.eval get hs
      execute vector name w text (intWord a.val) (intWord b.val)) := by
  simp only [Expr.eval, run checked]
  rfl

end ViveProofs.Renderer.Packed
