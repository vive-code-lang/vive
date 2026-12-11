-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Tasks

/-!
# Deduplicating reachable states

PC labels and fork structure route each task to a bucket. Equality
tests compare the entire state including the heap, row metadata, TLS
and continuations before the search coalesces two entries.
-/
namespace Vive.C.Service.Body.Scheduling


/-- Neighboring states often share immutable frame data. Fall back to
    structural equality whenever the pointers differ. -/
@[inline] private def shared [DecidableEq α] : DecidableEq α :=
  fun a b => withPtrEqDecEq a b fun _ => inferInstance

local instance : DecidableEq Function := shared
local instance : DecidableEq (Std.HashMap Nat Storage.Location) := shared

deriving instance DecidableEq for Local, World, Frame, Caller, Thread, Passing, Captured, Scope

local instance sameScope : DecidableEq Scope := shared
local instance sameThread : DecidableEq Thread := shared

deriving instance DecidableEq for Task

private def labels : Task → UInt64
  | .active t _ | .part t _ | .blocked t _ _ => mixHash (hash t.frame.fn.symbol) (hash t.frame.next)
  | .done code _ | .exit code => hash code
  | .queued => 0
  | .joined _ l r => mixHash (labels l) (labels r)

private instance : Hashable State := ⟨fun s => labels s.1⟩

def unique : List State → List State
  | [] => []
  | [x] => [x]
  | states => (Std.HashSet.ofList states).toList

@[simp] theorem mem_unique : s ∈ unique xs ↔ s ∈ xs := by
  unfold unique
  split <;> simp [Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

end Vive.C.Service.Body.Scheduling
