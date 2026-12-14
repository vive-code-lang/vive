-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Truncation
import ViveProofs.Arithmetic.Conversion.Effect
import ViveProofs.Arithmetic.Conversion.Input

/-! The same decision tree covers concrete and specialized casts. -/
namespace ViveProofs.Arithmetic.Conversion.Truncation
open Vive.Core
open Vive.IEEE (Raw Precision)
open Vive.Compiler.Correspondence.Conversion
open Reference (integerValue)
export Vive.Compiler.Correspondence.Conversion.Truncation (tree schema)

def truncated (p : Precision) (d : IntDomain) (x : Raw p) :=
  (((Vive.IEEE.Ambient.integral (Vive.IEEE.decode p x)).bind (Arithmetic.checked d)).map intWord).map (integerValue d)

theorem tree_eval (valid : Representable d) (p : Precision) (x : Raw p) :
    (tree p d).eval (inputs (unary (.fp p x))) = truncated p d x := by
  have input := raw_input p x (unary_float p x)
  have exact_ := checked_value valid x input
  rw [Floating.Truncation.reference] at exact_
  exact exact_

end ViveProofs.Arithmetic.Conversion.Truncation
