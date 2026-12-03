-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Reclaim

/-! When the arena is ready the group calls the actual dispatcher
    with the smaller of the worker and job counts. The final
    indexed value comes from the dispatcher’s result arena. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Provider (Oracle)
open Dialogue (Env Guarantees)
open SharedCell.Creation (offered)
variable {l : Linked source p q} {x : Input} {oracle : Oracle σ} {load : σ → Store}
  {e : Env} {base : Store} {id_ : UInt64}
  (given : Supply l x oracle load)
include given

private theorem finish_ (enabled_ : x.active flag) (made : offered x.policy x.memory) (fresh : Fresh base id_)
    (ok : x.allocate.1) (trace : Lane.History l.act x.prepared flag xs t d) (done_ : Lane.ended t d)
    (first : First x 5 e) (opened : Opened id_ 2 e) (pool : Prepared x 1 e)
    (policy : e.policy = x.policy) (memory : e.mem = t.memory)
    (state : (l.scope x base clones id_).lent.ready load t.original d h) :
    Guarantees p oracle (Dialogue.primitive .finish #[Dialogue.itemAt 1 0]
      (l.bindings.reclaim 3 true) (l.bindings.reclaim 3 true)) e h (post l.act x base clones flag load) := by
  have cfg : e.policy = t.policy := policy.trans trace.shape.2.2.1.symm
  have old : x.pool = t.pool := trace.shape.2.1.symm
  have calc_ := finishEffect t
  rw [← cfg,← memory,← old,← held,← pool.take] at calc_
  apply Guarantees.operate calc_
  exact given.collected enabled_ made fresh ok trace done_ first.bind opened.bind rfl rfl state

theorem Supply.dispatch (enabled_ : x.active flag) (made : offered x.policy x.memory) (fresh : Fresh base id_)
    (valid : l.valid x.prepared) (ok : x.allocate.1)
    (first : First x 4 e) (size : Counted x 3 e) (opened : Opened id_ 1 e) (pool : Prepared x 0 e)
    (policy : e.policy = x.policy) (memory : e.mem = x.pending)
    (state : (l.scope x base clones id_).lent.ready load x.buffer flag h) :
    Guarantees p oracle l.bindings.dispatch e h (post l.act x base clones flag load) := by
  let s := (l.scope x base clones id_).lent
  have args : e.slots workerArgs = Workers.actual s x.pool x.lanes := first.dispatch size opened pool
  apply Guarantees.call
  intro stop m k ran
  rw [args,policy,memory,l.workers.execution l.dispatch.body.local_] at ran
  have self_ : p.findProc? l.workers.proc.decl.name = some l.workers.proc := by
    rw [Provider.Calls.name_of l.workers.selected]; exact l.workers.selected
  obtain ⟨⟨slots,rfl,see⟩,xs,t,d,history,end_,queue,rfl⟩ :=
    l.dispatch.history (s := s) (r := x.prepared) self_ (given.ports id_) l.workerType valid state ran
  rw [args]
  refine ⟨true,slots,rfl,Workers.keepProfile (expected := Workers.actual s x.pool x.lanes) see,?_⟩
  exact finish_ given enabled_ made fresh ok history end_ first.bind opened.bind pool.bind policy rfl queue

theorem Supply.prepare (enabled_ : x.active flag) (made : offered x.policy x.memory) (fresh : Fresh base id_)
    (valid : l.valid x.prepared) (old : live x base clones flag)
    (first : First x 3 e) (size : Counted x 2 e) (opened : Opened id_ 0 e)
    (policy : e.policy = x.policy) (memory : e.mem = x.provided)
    (state : (l.scope x base clones id_).lent.ready load x.buffer flag h) :
    Guarantees p oracle (Dialogue.primitive .prepare #[Dialogue.wordAt 2 0] l.bindings.dispatch (l.bindings.reclaim 1 false))
      e h (post l.act x base clones flag load) := by
  have take := x.prepareEffect
  rw [←policy,←memory,←size.size] at take
  apply Guarantees.operate take
  unfold pendingSlots pendingMemory
  cases set : x.allocate.1
  · exact given.rollback enabled_ made fresh old set first.bind opened.bind rfl state
  · exact given.dispatch enabled_ made fresh valid set first.bind size.bind opened.bind rfl policy rfl state

end Vive.Core.Reference.Library.TaskGroup.Group
