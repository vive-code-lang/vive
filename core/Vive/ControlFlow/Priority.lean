-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Forest

namespace Vive.ControlFlow

/-- A block's priority is its reverse postorder position or one past its
    last predecessor, whichever is later. Writes go in nondecreasing
    order, so one pass suffices even when a header has several latches. -/
def priorities? (edges : Forest.Graph) : Option (Array Nat) := do
  let order ← Forest.order? edges 0
  let mut ranks := Array.replicate edges.size 0
  let mut i := 0
  for pc in order do
    ranks := ranks.set! pc i
    i := i+1
    for dst in edges[pc]! do ranks := ranks.set! dst i
  return ranks

end Vive.ControlFlow
