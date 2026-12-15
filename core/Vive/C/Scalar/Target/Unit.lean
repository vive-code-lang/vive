-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Preprocessor.Projection

/-! Scalar and view workers select the same balanced speed directives.
    Other conditions remain available to the function reader. -/
namespace Vive.C.Scalar.Preprocessor
open Vive.C.Preprocessor

abbrev Macros := String → Bool

def speed (macros : Macros) := macros Speed.optimized && !macros Speed.size

abbrev sensitive := Projection.sensitive
abbrev specialize := Projection.specialize

def active (macros : Macros) :=
  Projection.source {builtin := fun _ => none}
    (Speed.environment (macros Speed.optimized) (macros Speed.size))

end Vive.C.Scalar.Preprocessor
