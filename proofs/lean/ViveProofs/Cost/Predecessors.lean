-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Predecessors
import ViveProofs.Cost.Memoization

/-! The predecessor pass counts incoming edges with multiplicity and
    adds a synthetic predecessor at entry. It may retain extra sites
    to handle a delayed success queued across a refusal backedge. -/
namespace ViveProofs.Cost.Admission

open Vive.Core
open Worklist (weight)
open Memoization.Graph (seed)

/-- Static edges in visit order, before learning which refusals are
    infeasible in this program. -/
def targets (code : Array Instr) (pc : Nat) := code[pc]!.successors.reverse

def parents (code : Array Instr) (pc : Nat) :=
  weight (fun i => (targets code i).count pc) (List.range code.size)

private theorem registered (code : Array Instr) (pc : Nat) (sources : List Nat) :
    weight (fun i => (targets code i).count pc) sources ≤
      (sources.flatMap fun i => Check.Flow.registered code code[i]!).count pc := by
  induction sources with
  | nil => simp
  | cons i is ih =>
    have h := (Check.Flow.registered_contains code code[i]!).count_le pc
    simpa [targets,List.count_reverse] using Nat.add_le_add h ih

/-- Every instruction whose frame the production pass leaves transient
    has at most one incoming edge, counting the entry seed. -/
theorem predecessor_bound (code : Array Instr) (pc : Nat) (hi : pc < code.size) :
    seed pc + parents code pc ≤ (Check.Flow.predecessors code)[pc]! := by
  rw [Check.Flow.predecessor_count _ _ hi,List.count_cons]
  simp only [beq_iff_eq,eq_comm (a := 0)]
  have h : parents code pc ≤ (Check.Flow.incoming code).count pc := registered code pc _
  unfold seed
  omega

end ViveProofs.Cost.Admission
