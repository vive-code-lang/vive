-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BytePredicateRun
import Vive.Core.Optimize.BytePredicates
import Vive.Core.Optimize.PackedPredicate
import Vive.Core.Optimize.EqualFields
import Vive.Core.Optimize.TableScans

namespace Vive.Core.Optimizer

/-- A masked scan enters at the accepting latch. The other scans replace
    the prefix test at the loop header. -/
inductive PrefixScan (p : CheckedProc) where
  | packed (plan : PackedPredicate.Plan)
  | masked (plan : BytePredicateRun.Plan)
  | predicate (plan : BytePredicates.Plan)
  | literal (plan : TableScans.Comparison p)
  | equalFields {head : Nat} (plan : EqualFields.Prefix p head)

end Vive.Core.Optimizer
