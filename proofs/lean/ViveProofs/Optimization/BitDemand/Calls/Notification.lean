-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Masks
import ViveProofs.Optimization.BitDemand.Calls.Dependencies

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open Vive.Core.BitDemand (Inputs)

def Allocated (net : Network g) (ins : Inputs) := ∀ n, ins.contains n ↔ n ∈ net.active

theorem Allocated.notify (h : Allocated net ins) (caller : n ∈ net.active) :
    Allocated net (notify net ins n masks).1 := by
  intro k
  unfold Vive.Core.BitDemand.Calls.notify
  dsimp only
  split
  · by_cases eq : n = k
    · subst k; simp [caller]
    · simpa [Std.HashMap.contains_insert,eq] using h k
  · exact h k

theorem changed (net : Network g) (ins : Inputs) (n : String) (args : Masks) (k : String) :
    (notify net ins n args).1.get! k = if n = k then merge (ins.get! k) args else ins.get! k := by
  unfold notify
  dsimp only
  by_cases eq : n = k
  · subst k
    split <;> simp_all
  · split <;> simp [Std.HashMap.getElem!_insert,eq]

theorem more (net : Network g) (ins : Inputs) (n : String) (args : Masks) (k : String) :
    Grows (ins.get! k) ((notify net ins n args).1.get! k) := by
  rw [changed]
  split
  · exact merge_grows _ _
  · exact .self

theorem enough (net : Network g) (ins : Inputs) (n : String) (args : Masks) :
    Covers args ((notify net ins n args).1.get! n) := by
  rw [changed,if_pos rfl]
  exact merge_covers _ _

/-- If a worker was not scheduled for an input change, its report
will see the same input arrays at all of its direct call sites. -/
theorem unchanged (h : Connected net) (source : n ∈ net.active) (dest : k ∈ net.active)
    (quiet : k ∉ (notify net ins n args).2) : SameInputs (proc net k) ins (notify net ins n args).1 := by
  unfold notify at *
  dsimp only at *
  split at quiet
  · rename_i take
    rw [if_pos take]
    intro w dep
    have diff : n ≠ w := fun eq => quiet (h.callers k dest n source (eq ▸ dep))
    simp [Std.HashMap.getElem?_insert,diff]
  · rename_i skip_
    rw [if_neg skip_]
    exact fun _ _ => rfl

theorem wakes (h : Connected net) (source : n ∈ net.active) (asked : k ∈ (notify net ins n args).2) :
    k ∈ net.active := by
  unfold notify at asked
  dsimp only at asked
  split at asked
  · exact h.neighbors n source k (List.mem_append_left _ asked)
  · contradiction

end ViveProofs.Optimization.BitDemand.Calls
