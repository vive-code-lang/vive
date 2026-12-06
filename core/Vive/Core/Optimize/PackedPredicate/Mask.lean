-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ByteScan

namespace Vive.Core.PackedPredicate

structure Equality where
  mask : UInt64
  bits : UInt64
  onTrue : Bool

/-- At or above the threshold's lowest set bit, every selected bit must
    be set to reach the threshold. Lower bits cannot change that result. -/
def equality? (test : ByteScan.Test UInt64) (mask : UInt64) : Option Equality :=
  if test.cmp == .eq then some ⟨mask, test.bound, test.onTrue⟩
  else
    let k := if (test.cmp == .le) == test.byteOnLeft then test.bound + 1 else test.bound
    if test.bound ≤ k ∧ mask &&& (k ||| -k) = k then
      some ⟨k, k, test.onTrue != test.byteOnLeft⟩
    else none

end Vive.Core.PackedPredicate
