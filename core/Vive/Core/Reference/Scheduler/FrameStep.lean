-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution
import Vive.Core.Reference.Provider.Scheduled

namespace Vive.Core.Reference.Scheduler

theorem issueOwner_rows (rows : Array System.Row) (i : Nat) (log : AllocationLog) (slot : Option Value) :
    (issueOwner rows i log slot).1 = rows.set! i (issuedRow rows[i]!) ∨
    ((issueOwner rows i log slot).1 = rows ∧ ∀ id xs, slot ≠ some (.owner id xs)) := by
  unfold issueOwner
  split
  · exact .inl rfl
  · exact .inr ⟨rfl,by assumption⟩

@[simp] theorem issueOwner_size : (issueOwner banks i log value).1.size = banks.size := by
  rcases issueOwner_rows banks i log value with made | ⟨same,_⟩
  · rw [made]; simp
  · rw [same]

/-- Observers of the active frame, stack and memory can ignore bank
    bookkeeping. Either an allocation is denied or the value machine advances. -/
inductive FrameStep (p : Checked) (cfg : Vive.Runtime.Service.RunOptions) (policy : RunPolicy)
    (a : Activation) (m : Memory) : Task → Memory → Prop where
  | denied (get : allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = some (i,n,issue))
      (blocked : allocationDenied cfg a i issue = true) :
      FrameStep p cfg policy a m (.active {a with frame := {a.frame with pc := n}}) m
  | stop (ran : Machine.advance p policy a.frame a.stack m = .ok (.stop result next)) :
      FrameStep p cfg policy a m (.returned result a.held a.banks) next
  | next (ran : Machine.advance p policy a.frame a.stack m = .ok (.next b.frame b.stack next)) :
      FrameStep p cfg policy a m (.active b) next

theorem allocation_refusal (get : allocation? decl ins = some (i,n,issue)) :
    ∃ op y, ins = .step op y n ∧ Provider.canRefuse op := by
  cases ins <;> try contradiction
  rename_i op yes no
  cases op <;> try contradiction
  case' reserve => dsimp only [allocation?] at get; split at get <;> try contradiction
  all_goals cases get; exact ⟨_,_,rfl,rfl⟩

/-- The allocation check either refuses without changing the world or
    yields the result of the remaining instruction. -/
theorem preflight {resume : Result (Task × World)}
    (ran : (do
      if let some (i,n,issue) := allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! then
        if allocationDenied cfg a i issue then return (Task.active {a with frame := {a.frame with pc := n}},w)
      resume : Result (Task × World)) = .ok out) :
    (∃ i n issue, allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = some (i,n,issue) ∧
      allocationDenied cfg a i issue = true ∧ out = (.active {a with frame := {a.frame with pc := n}},w)) ∨
    resume = .ok out := by
  split at ran
  · rename_i get
    split at ran
    · rename_i blocked
      cases ran
      exact .inl ⟨_,_,_,get,blocked,rfl⟩
    · exact .inr ran
  · exact .inr ran

theorem frame_step (ran : advanceFrame p cfg policy a w = .ok (t,v)) : FrameStep p cfg policy a w.memory t v.memory := by
  rcases preflight ran with ⟨_,_,_,get,blocked,done⟩ | ran
  · cases done
    exact .denied get blocked
  · obtain ⟨next,step,done⟩ := Result.bind_ok ran
    cases next with
    | stop => cases done; exact .stop step
    | next f stack m =>
      simp only [bind,Except.bind,pure,Except.pure] at done
      repeat' first | cases done; exact .next step | split at done <;> try contradiction

end Vive.Core.Reference.Scheduler
