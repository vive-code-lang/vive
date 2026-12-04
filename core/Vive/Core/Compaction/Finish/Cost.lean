-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Compaction

/-! The finish worker either closes and returns, or visits each unread
element with a read and a keep before reaching its exhausted close. -/
namespace Vive.Core.Compaction.Finish

def cost (c : Compaction α) := if c.holes = 0 ∨ c.pending.size = 0 then 2 else 2*c.pending.size + 4

/-- `cost` is the least budget at which the complete result appears. -/
def Budget (run : Nat → α) (empty value : α) (cost : Nat) :=
  ∀ fuel, run fuel = if cost ≤ fuel then value else empty

namespace Budget

variable {run rest : Nat → α}

theorem one (zero : run 0 = empty) (any : ∀ n, run (n+1) = value) : Budget run empty value 1 := by
  intro fuel
  cases fuel
  · exact zero
  · simpa using any _

theorem before (tail : Budget rest empty value cost_) (zero : run 0 = empty)
    (step : ∀ n, run (n+1) = rest n) : Budget run empty value (cost_+1) := by
  intro fuel
  cases fuel
  · simpa using zero
  · simpa using (step _).trans (tail _)

end Budget
end Vive.Core.Compaction.Finish
