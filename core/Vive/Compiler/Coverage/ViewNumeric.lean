-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Routing
import Vive.Core.Native.ViewC.Numeric

/-! Report the arithmetic assumptions of the inspected byte workers.
    Reinterpretation of an encoding uses the bit-preserving storage model.
    Computation additionally requires the specified primitive's exact result. -/
namespace Vive.Compiler.Coverage.ViewNumeric
open Core.Native.ViewC

def assumptions (group : List (Group.Member p texts)) : List String :=
  let required := ((group.flatMap (Numeric.primitives ·.worker)).map C.Floating.Primitive.spelling).eraseDups
  if required.isEmpty then [] else
    ["The worker arithmetic uses the exact Reference result bits, including the arithmetic NaN encoding, for " ++ String.intercalate ", " required]

end Vive.Compiler.Coverage.ViewNumeric
