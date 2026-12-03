-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Iteration

namespace Vive.C.Scalar.Ordered
open Core.IR Core.Loops

/-- The mathematical trip for a pretest of a forward unsigned induction.
    The control labels have no effect on the comparison or count. -/
def ascent (cmp : Cmp) (stride : UInt64) : Trip :=
  { (default : Trip) with relation := cmp.edge true, step := stride.toNat, phase := 0, postTest := false }

end Vive.C.Scalar.Ordered
