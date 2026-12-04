-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Routing
import Vive.Core.Native.ViewC.Numeric

/-! Report the arithmetic assumptions of the inspected byte workers.
    Reinterpretation of an encoding uses the bit-preserving storage model.
    Computation additionally requires the specified primitive's exact result. -/
namespace Vive.Compiler.Coverage.ViewNumeric
open Core.Native.ViewC

def primitives (group : List (Group.Member p texts)) : List String :=
  ((group.flatMap (Numeric.primitives ·.worker)).map C.Floating.Primitive.spelling).eraseDups

def assumptions (group : List (Group.Member p texts)) (also : List String) : List String :=
  let required := (primitives group ++ also).eraseDups
  if required.isEmpty then [] else
    ["The worker arithmetic uses the exact Reference result bits, including the arithmetic NaN encoding, for " ++ String.intercalate ", " required]

def admission (strict : Bool) := if strict then
  ["The source comparison applies to threads admitted by the parsed architecture-specific IEEE control test. Ineligible threads refuse before range preflight or worker entry, preserving all caller objects"] else []

end Vive.Compiler.Coverage.ViewNumeric
