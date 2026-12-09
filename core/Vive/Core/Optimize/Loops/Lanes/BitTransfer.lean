-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ByteLayout

namespace Vive.Core.Loops.Lanes.Prefix.Predicate

/-- One unsigned cell and the bits of its incoming state that it propagates. -/
structure Transfer where
  generate : UInt64
  propagate : UInt64

def Transfer.apply (a : Transfer) (x : UInt64) := a.generate ^^^ (a.propagate &&& x)
def Transfer.follow (a b : Transfer) : Transfer := ⟨a.apply b.generate, a.propagate &&& b.propagate⟩

/-- The vector negation and the all-ones padding both use the cell's width. -/
def sample (layout : ByteLayout) (zero one : UInt64) : Transfer :=
  ⟨zero, -(one ^^^ zero) &&& layout.maxValue⟩

end Vive.Core.Loops.Lanes.Prefix.Predicate
