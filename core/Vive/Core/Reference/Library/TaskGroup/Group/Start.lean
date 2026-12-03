-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Prepare

/-! The launch decision uses one token query and the original
    queue length. An empty queue or prior cancellation goes
    directly to indexed storage allocation. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Provider (Oracle)
open Dialogue (Env Guarantees)
open SharedCell.Creation (offered)
variable {bindings : Bindings} {ty : Ty} {journal : Journal α} {allowed : Prop}
  {x : Input} {oracle : Oracle σ} {load : σ → Store} {e : Env} {base : Store} {id_ : UInt64}
  (given : Workflow p oracle load bindings ty journal allowed x)
include given

theorem Workflow.start (enabled_ : x.active flag) (valid : allowed)
    (first : First x 2 e) (size : Counted x 1 e) (policy : e.policy = x.policy) (memory : e.mem = x.memory)
    (initial : live x (load h) clones flag) :
    Guarantees p oracle bindings.start e h (received journal x (load h) clones flag load) := by
  apply Guarantees.call
  intro stop m k ran
  rw [first.request,policy,memory] at ran
  rcases given.opened initial ran with ⟨⟨slots,rfl,see⟩,rfl,same⟩ | ⟨id_,⟨slots,rfl,see⟩,rfl,made,free,state⟩
  · rw [first.request]
    refine ⟨false,slots,rfl,closedProfile see,?_⟩
    apply Guarantees.done
    unfold received; rw [first.bind.args,same]; exact .decline enabled_
  · refine ⟨true,slots,rfl,openedProfile see,?_⟩
    exact given.prepare enabled_ made free valid initial first.bind size.bind see policy rfl state

omit given in
private theorem short (started : x.workers ≠ 0) (skip_ : flag = true ∨ x.jobs.size = 0)
    (first : First x 2 e) (size : Counted x 1 e) (policy : e.policy = x.policy) (memory : e.mem = x.memory) :
    Guarantees p oracle empty e h (received journal x (load h) clones flag load) := by
  have take := x.directEffect
  rw [←policy,←memory,←size.size] at take
  apply Guarantees.operate take
  have response := Report.direct (work := journal) (base := load h) (clones := clones) started skip_
  unfold Input.short at response
  unfold resultSlots
  cases flag_ : x.direct.1 <;> rw [flag_] at response
  · apply Guarantees.done
    rw [first.bind.args]
    exact response
  · apply Guarantees.done
    have eq : (e.bind (box x.bare) x.direct.2).slots (output 3 (Dialogue.itemAt 3 1) (Dialogue.itemAt 0 0)) =
        x.finish x.buffer (some x.bare) := first.bind.empty rfl
    change received _ _ _ _ _ _ (.returned true ((e.bind (box x.bare) x.direct.2).slots _)) _ _
    rw [eq]; exact response

theorem Workflow.checked (enabled_ : x.workers ≠ 0) (valid : allowed)
    (first : First x 2 e) (size : Counted x 1 e) (flag_ : Prefix (checkedArgs x flag) (e.values 0))
    (policy : e.policy = x.policy) (memory : e.mem = x.memory) (initial : live x (load h) clones flag) :
    Guarantees p oracle bindings.checked e h (received journal x (load h) clones flag load) := by
  apply Guarantees.branch
  rw [status flag_]
  cases flag
  · apply Guarantees.branch
    split
    · rename_i none_
      exact short enabled_ (.inr (size.zero.mp none_)) first size policy memory
    · rename_i many
      exact given.start ⟨enabled_,rfl,fun z => many (size.zero.mpr z)⟩ valid first size policy memory initial
  · exact short enabled_ (.inl rfl) first size policy memory

end Vive.Core.Reference.Library.TaskGroup.Group
