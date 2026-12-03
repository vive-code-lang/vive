-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Reclaim

/-! When the arena is ready the group calls the actual dispatcher
    with the smaller of the worker and job counts. The final
    indexed value comes from the dispatcher’s result arena. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Provider (Oracle)
open Dialogue (Env Guarantees)
open SharedCell.Creation (offered)
variable {bindings : Bindings} {ty : Ty} {journal : Journal α} {allowed : Prop}
  {x : Input} {oracle : Oracle σ} {load : σ → Store} {e : Env} {base : Store} {id_ : UInt64}
  (given : Workflow p oracle load bindings ty journal allowed x)
include given

private theorem finish_ (enabled_ : x.active flag) (made : offered x.policy x.memory) (fresh : Fresh base id_)
    (ok : x.allocate.1) (trace : journal x.prepared flag xs t d) (done_ : Lane.ended t d)
    (first : First x 5 e) (opened : Opened id_ 2 e) (pool : Prepared x 1 e)
    (tpool : t.pool = x.pool) (tpolicy : t.policy = x.policy) (policy : e.policy = x.policy) (memory : e.mem = t.memory)
    (state : (x.scope base clones ty id_).lent.ready load t.original d h) :
    Guarantees p oracle (Dialogue.primitive .finish #[Dialogue.itemAt 1 0]
      (bindings.reclaim 3 true) (bindings.reclaim 3 true)) e h (received journal x base clones flag load) := by
  have cfg : e.policy = t.policy := policy.trans tpolicy.symm
  have old : x.pool = t.pool := tpool.symm
  have calc_ := finishEffect t
  rw [← cfg,← memory,← old,← held,← pool.take] at calc_
  apply Guarantees.operate calc_
  exact given.collected enabled_ made fresh ok trace done_ first.bind opened.bind rfl rfl state

theorem Workflow.dispatch (enabled_ : x.active flag) (made : offered x.policy x.memory) (fresh : Fresh base id_)
    (valid : allowed) (ok : x.allocate.1)
    (first : First x 4 e) (size : Counted x 3 e) (opened : Opened id_ 1 e) (pool : Prepared x 0 e)
    (policy : e.policy = x.policy) (memory : e.mem = x.pending)
    (state : (x.scope base clones ty id_).lent.ready load x.buffer flag h) :
    Guarantees p oracle bindings.dispatch e h (received journal x base clones flag load) := by
  let s := (x.scope base clones ty id_).lent
  have args : e.slots workerArgs = Workers.actual s x.pool x.lanes := first.dispatch size opened pool
  apply Guarantees.call
  intro stop m k ran
  rw [args,policy,memory] at ran
  obtain ⟨⟨slots,rfl,see⟩,xs,t,d,history,end_,queue,tpool,tpolicy,rfl⟩ := given.performed valid state ran
  rw [args]
  refine ⟨true,slots,rfl,Workers.keepProfile (expected := Workers.actual s x.pool x.lanes) see,?_⟩
  exact finish_ given enabled_ made fresh ok history end_ first.bind opened.bind pool.bind tpool tpolicy policy rfl queue

theorem Workflow.prepare (enabled_ : x.active flag) (made : offered x.policy x.memory) (fresh : Fresh base id_)
    (valid : allowed) (old : live x base clones flag)
    (first : First x 3 e) (size : Counted x 2 e) (opened : Opened id_ 0 e)
    (policy : e.policy = x.policy) (memory : e.mem = x.provided)
    (state : (x.scope base clones ty id_).lent.ready load x.buffer flag h) :
    Guarantees p oracle (Dialogue.primitive .prepare #[Dialogue.wordAt 2 0] bindings.dispatch (bindings.reclaim 1 false))
      e h (received journal x base clones flag load) := by
  have take := x.prepareEffect
  rw [←policy,←memory,←size.size] at take
  apply Guarantees.operate take
  unfold pendingSlots pendingMemory
  cases set : x.allocate.1
  · exact given.rollback enabled_ made fresh old set first.bind opened.bind rfl state
  · exact given.dispatch enabled_ made fresh valid set first.bind size.bind opened.bind rfl policy rfl state

end Vive.Core.Reference.Library.TaskGroup.Group
