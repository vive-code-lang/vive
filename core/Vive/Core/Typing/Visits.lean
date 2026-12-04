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

noncomputable def restrict (code : Array Instr) (a : AtPC) (pc : Nat) := by
  classical
  exact if ProcFlow.Visited code pc then a pc else none

theorem restrict_some {pc : Nat} : restrict code a pc = some s ↔ ProcFlow.Visited code pc ∧ a pc = some s := by
  classical
  unfold restrict
  split <;> simp_all

theorem Solution.restrict (ok : Solution g code a) : Solution g code (Flow.restrict code a) := by
  classical
  constructor
  · intro pc hi v h
    exact ok.scope pc hi v (Option.mem_toList.mpr (restrict_some.mp (Option.mem_toList.mp h)).2)
  · simpa only [Accepts,Flow.restrict,ProcFlow.Visited.entry,if_true] using ok.entry
  intro i v ins at_ fetch k out next
  obtain ⟨visit,hit⟩ := restrict_some.mp at_
  have seen := visit.edge fetch next.member
  simpa only [Accepts,Flow.restrict,seen,if_true] using ok.next i v ins hit fetch k out next

/-- A principal assignment can have no extraneous sites. Restricting
    any solution to the sites visited from entry yields a solution. -/
theorem Solution.visited (ok : Solution g code a) (least : ∀ u, Solution g code u → Finer g code a u)
    (hi : pc < code.size) (active : a pc = some s) : ProcFlow.Visited code pc := by
  obtain ⟨_,hit,_⟩ := least _ ok.restrict pc hi s active
  exact (restrict_some.mp hit).1

theorem Principal.visited (best : Principal g code t) (hi : pc < code.size) (active : lookup t pc = some s) :
    ProcFlow.Visited code pc := best.1.visited best.2 hi active

end Flow
end Vive.Core.Typing
