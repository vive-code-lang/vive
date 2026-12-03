-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Collection

/-! Public group guarantees. A successful return partitions the
    inputs into unstarted jobs and indexed task results. An
    unsuccessful return restores the queue and all held resources. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Machine (Stop)
open SharedCell.Creation (charged)
variable {x : Input}

private theorem bare_ : x.finish x.buffer (some x.bare) = returned x [] := by
  simp [returned,Input.bare,Input.buffer,suffix]

private theorem halted (h : flag = true ∨ x.jobs.size = 0) : Lane.ended x.prepared flag := by
  rcases h with done_|empty
  · exact .inl done_
  right; simp [Claim.Request.ok,Claim.Request.more,Input.prepared,empty]

def Complete (act : Lane.Callback) (x : Input) (base : Store) (clones : Nat) (flag : Bool) (slots : Slots) (last : Store) :=
  ∃ xs t d, Lane.History act x.prepared flag xs t d ∧ Lane.ended t d ∧
    slots = returned x xs ∧ last = signaled x base clones d

theorem Outcome.success (init : live x base clones flag) (h : Outcome act x base clones flag (.returned true slots) m last) :
    Complete act x base clones flag slots last := by
  generalize eq : Stop.returned true slots = out at h
  cases h with
  | direct enabled_ stop =>
    obtain ⟨ok,rfl⟩ := Stop.returned.inj eq
    exact ⟨[],x.prepared,flag,.nil,halted stop,by simp [Input.short,←ok,bare_],init.kept.symm⟩
  | complete _ _ _ trace done_ =>
    obtain ⟨_,rfl⟩ := Stop.returned.inj eq
    exact ⟨_,_,_,trace,done_,result_eq trace,rfl⟩
  | disabled _ | decline _ | denied _ _ _ => cases eq

theorem Report.handles (h : Report work x base clones flag stop m last) :
    last.bank = base.bank ∧ last.shares = base.shares := by
  cases h <;> exact ⟨rfl,rfl⟩

theorem Outcome.handles (h : Outcome act x base clones flag stop m last) :
    last.bank = base.bank ∧ last.shares = base.shares :=
  Report.handles h

private theorem refused_request (no : (Reference.request policy m n).1 = false) :
    (Reference.request policy m n).2 = charged m false := by
  unfold Reference.request at *
  split at no
  · contradiction
  rename_i notZero
  simp only [if_neg notZero]
  change (decide (m.held+n ≤ policy.maxElements) && (policy.denyAttempt != some m.attempts)) = false at no
  simp [no,charged]

theorem Report.failure (h : Report work x base clones flag (.returned false slots) m last) :
    slots = x.args ∧ last = base ∧ ∃ n, n ≤ 2 ∧ m = {x.memory with attempts := x.memory.attempts+n} := by
  generalize eq : Stop.returned false slots = out at h
  cases h with
  | disabled _ => exact ⟨(Stop.returned.inj eq).2,rfl,0,by decide,rfl⟩
  | direct _ _ =>
    obtain ⟨ok,rfl⟩ := Stop.returned.inj eq
    exact ⟨by simp [Input.short,Input.args,←ok],rfl,1,by decide,refused_request ok.symm⟩
  | decline _ => exact ⟨(Stop.returned.inj eq).2,rfl,1,by decide,rfl⟩
  | denied _ _ no =>
    have bad := refused_request no
    change x.allocate.2 = _ at bad
    rw [bad]
    exact ⟨(Stop.returned.inj eq).2,rfl,2,by decide,rfl⟩
  | complete _ _ _ _ _ => cases eq

theorem Outcome.failure (h : Outcome act x base clones flag (.returned false slots) m last) :
    slots = x.args ∧ last = base ∧ ∃ n, n ≤ 2 ∧ m = {x.memory with attempts := x.memory.attempts+n} :=
  Report.failure h

theorem Report.returned (h : Report work x base clones flag stop m last) : ∃ ok slots, stop = .returned ok slots := by
  cases h <;> exact ⟨_,_,rfl⟩

theorem Outcome.returned (h : Outcome act x base clones flag stop m last) : ∃ ok slots, stop = .returned ok slots :=
  Report.returned h

end Vive.Core.Reference.Library.TaskGroup.Group
