-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Core.SSA.Builder

/-- Locate the first entry outside a sorted prefix in [lo, hi). -/
@[specialize] def boundary (before : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo+hi)/2
    if before mid then boundary before (mid+1) hi else boundary before lo mid
  else lo
termination_by hi - lo
decreasing_by all_goals simp_wf; omega

/-- Last indexed write inside the half-open instruction range. Walking
    predecessors often reaches a block before the first write. -/
@[inline] def latest? [Inhabited α] (writes : Array (Nat × α)) (head pc : Nat) : Option (Nat × α) :=
  if first : 0 < writes.size then
    if writes[0].1 < pc then
      let stop := boundary (fun i => writes[i]!.1 < pc) 1 writes.size
      let previous := writes[stop-1]!
      if head ≤ previous.1 then some previous else none
    else none
  else none

end Vive.Core.SSA.Builder
