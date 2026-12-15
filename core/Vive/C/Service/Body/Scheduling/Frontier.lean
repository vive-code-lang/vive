-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Tasks

/-!
# Deduplicating reachable states

Tasks at the same label can have different frame addresses when
sibling workers start in a different order. Hash both the address
and label along the fork tree. Equality still compares full states,
including the heap, row metadata, thread locals and continuations.
-/
namespace Vive.C.Service.Body.Scheduling


local instance [DecidableEq α] : DecidableEq (Array α) := sharedEq
local instance : DecidableEq Function := sharedEq
local instance : DecidableEq (Std.HashMap Nat Storage.Location) := sharedEq

/-- Equal workers determine equal declaration lists. -/
local instance (vs : Mapped.Body.Vars) : DecidableEq {xs // xs = vs} :=
  fun a b => isTrue (Subtype.ext (a.property.trans b.property.symm))

deriving instance DecidableEq for Local, World, Frame, Caller, Thread, Passing, Captured, Scope

local instance sameScope : DecidableEq Scope := sharedEq
local instance sameThread : DecidableEq Thread := sharedEq

deriving instance DecidableEq for Task

private def labels : Task → UInt64
  | .active t _ | .part t _ | .blocked t _ _ => mixHash (hash t.frame.base) (hash t.frame.next)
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

/-- Reuse the deduplication table to compare the new states with
    both the current frontier and an earlier one, in any order. -/
inductive Frontier (current earlier moves : List State) where
  | next (states : List State) (same : states = unique moves)
  | persistent (covered : current ⊆ moves ∨ earlier ⊆ moves)

def Frontier.build (current earlier : List State) : (moves : List State) → Frontier current earlier moves
  | [] => .next [] rfl
  | [s] =>
    if repeated : current ⊆ [s] ∨ earlier ⊆ [s] then .persistent repeated else .next [s] rfl
  | a::b::rest =>
    let set := Std.HashSet.ofList (a::b::rest)
    if repeated : current.all set.contains || earlier.all set.contains then
      have sub {xs : List State} (covered : xs.all set.contains) : xs ⊆ a::b::rest := fun _ mem => by
        simpa [set,Std.HashSet.contains_ofList] using List.all_eq_true.mp covered _ mem
      .persistent ((Bool.or_eq_true_iff.mp repeated).imp sub sub)
    else .next set.toList rfl

end Vive.C.Service.Body.Scheduling
