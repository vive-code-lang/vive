-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Principal
import Vive.Core.Instantiation.ReachProof

/-! An entry in a principal assignment is reachable in the syntactic
    graph used by the compiler to collect transitive requirements. -/
namespace Vive.Core.Typing

private theorem can_take (h : Proc.mayRefuse d quiet pc op) : op.canTakeFailure := by
  unfold Proc.mayRefuse at h
  split at h <;> first | rfl | assumption

theorem Next.member (edge : Next g pc s ins k t) : k ∈ Instr.successors ins := by
  cases edge with
  | jump => simp [Instr.successors,Instr.edges]
  | success => simp [Instr.successors,Instr.edges]
  | refusal h =>
    have both := can_take (Bool.and_eq_true_iff.mp h).1
    simp [Instr.successors,Instr.edges,both]
  | preflight _ => exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

namespace Flow

/-- A principal assignment can have no extraneous sites. Restricting
    any solution to the sites visited from entry yields a solution. -/
theorem Solution.visited (ok : Solution g code a) (least : ∀ u, Solution g code u → Finer g code a u)
    (hi : pc < code.size) (active : a pc = some s) : ProcFlow.Visited code pc := by
  classical
  let u := fun i => if ProcFlow.Visited code i then a i else none
  have only_ : Solution g code u := by
    constructor
    · intro i b t mem
      unfold u at mem
      split at mem
      · exact ok.scope i b t mem
      contradiction
    · simpa only [Accepts,u,ProcFlow.Visited.entry,if_true] using ok.entry
    intro i v ins at_ fetch k out next
    unfold u at at_
    split at at_ <;> try contradiction
    rename_i visit
    have seen := visit.edge fetch next.member
    simpa only [Accepts,u,seen,if_true] using ok.next i v ins at_ fetch k out next
  obtain ⟨_,hit,_⟩ := least _ only_ pc hi s active
  unfold u at hit
  split at hit <;> first | assumption | contradiction

theorem Principal.visited (best : Principal g code t) (hi : pc < code.size) (active : lookup t pc = some s) :
    ProcFlow.Visited code pc := best.1.visited best.2 hi active

end Flow
end Vive.Core.Typing
