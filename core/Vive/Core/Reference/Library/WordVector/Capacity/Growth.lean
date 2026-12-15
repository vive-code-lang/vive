-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! A single-element growth starts at four or doubles the current
    capacity. The result must fit in an unsigned word. -/
namespace Vive.Core.Reference.Library.WordVector.Capacity

def growth (cap : Nat) := if cap = 0 then 4 else cap+cap
def fits (n : Nat) := decide (growth n < 2^64)

theorem larger (n : Nat) : n < growth n := by unfold growth; split <;> omega

end Vive.Core.Reference.Library.WordVector.Capacity
