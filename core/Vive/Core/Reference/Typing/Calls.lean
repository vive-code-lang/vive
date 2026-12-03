-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Control
import Vive.Core.Reference.Provider.Calls

/-! Connect the interprocedural typing path and actual provider prefixes
    to the feasible instructions collected for the package call graph. -/
namespace Vive.Core.Reference.Typed.Calls

open Typing
open Provider.Calls (Closed name_of member_of LocalCode)

private theorem can_take (h : Proc.mayRefuse d quiet pc op) : op.canTakeFailure := by
  unfold Proc.mayRefuse at h
  split at h <;> first | rfl | assumption

theorem next_member (edge : Next g pc s ins k t) : k ∈ Instr.successors ins := by
  cases edge with
  | jump => simp [Instr.successors,Instr.edges]
  | success => simp [Instr.successors,Instr.edges]
  | refusal h =>
    have both := can_take (Bool.and_eq_true_iff.mp h).1
    simp [Instr.successors,Instr.edges,both]
  | preflight _ => exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem visited (h : Reached p root n q pc) : ProcFlow.Visited q.code pc := by
  induction h with
  | enter _ | call | callback => exact .entry
  | next _ found edge ih => exact ih.edge found (next_member edge)

theorem invokes (typed : WellTyped p root n) (reached : Reached p root n q pc)
    (call : q.code[pc]? = some (.step (.call name ts args ws) y z)) : q.Invokes name ts := by
  have ordinary := (Typing.reachable_typed typed reached).2.1
  exact .inl ⟨by simpa [CheckedProc.LocalBody,body] using ordinary,pc,_,_,_,_,visited reached,call⟩

theorem local_code (typed : WellTyped p root n) : LocalCode p := by
  intro q mem positive
  have pr := (typed.atProc q mem).2
  by_cases ok : body q
  · simpa [body,CheckedProc.LocalBody] using ok
  simp [ok,Array.isEmpty_iff] at pr
  simp [pr] at positive

/-- Callback declarations are attached to external providers or methods. -/
def CallbackPlacement (p : Checked) := ∀ q ∈ p.procs, q.decl.callback.isSome → ¬q.LocalBody

/-- Any set containing the root and closed under the actual package
    dependencies contains every active body, including callbacks. -/
theorem included (typed : WellTyped p root n) (place : CallbackPlacement p)
    (cl : Closed p accept) (start : accept root) (seen : Reached p root n q pc) : accept q.decl.name := by
  induction seen with
  | enter found => rwa [name_of found]
  | next _ _ _ ih => exact ih
  | call earlier site_ found _ ih =>
    rw [name_of found]
    exact cl _ (Typing.reachable_typed typed earlier).1 _ _ ih (invokes typed earlier site_)
  | callback earlier site_ found cb to_ _ ih =>
    rw [name_of to_]
    have first := cl _ (Typing.reachable_typed typed earlier).1 _ _ ih (invokes typed earlier site_)
    rw [← name_of found] at first
    exact cl _ (member_of found) _ _ first (.inr ⟨place _ (member_of found) (by simp [cb]),cb⟩)

end Vive.Core.Reference.Typed.Calls
