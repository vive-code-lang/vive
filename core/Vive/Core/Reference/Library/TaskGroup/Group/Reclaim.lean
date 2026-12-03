-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Workflow

/-! Recover the shared queue after preparation refusal or worker
    completion. Both paths close the cell and restore its former
    share count, retaining the final cancellation flag. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Provider (Oracle)
open Dialogue (Env Guarantees)
open SharedCell.Creation (offered)
variable {bindings : Bindings} {ty : Ty} {journal : Journal α} {allowed : Prop}
  {x : Input} {oracle : Oracle σ} {load : σ → Store} {e : Env} {base : Store} {id_ : UInt64}
  (given : Workflow p oracle load bindings ty journal allowed x)
include given

theorem Workflow.reclaim (opened : Opened id_ n e) (old : Fresh base id_)
    (state : (x.scope base clones ty id_).lent.ready load jobs flag h)
    (after : ∀ k, load k = signaled x base clones flag →
      end_ (.returned ok ((e.bind (Recovery.result jobs) (SharedCell.dispose e.mem)).slots (delivered n ok)))
        (SharedCell.dispose e.mem) k) :
    Guarantees p oracle (bindings.reclaim n ok) e h end_ := by
  apply Guarantees.call
  intro stop m k ran
  rw [opened.returning (x := x) (base := base) (clones := clones) (ty := ty)] at ran
  obtain ⟨rfl,rfl,returned⟩ := given.recovered state ran
  have seen : Prefix (Recovery.result jobs) (Recovery.result jobs) := by simp [Prefix]
  exact ⟨true,_,rfl,receiptProfile seen,.done (after _ (returned.trans old.restore))⟩

theorem Workflow.rollback (enabled_ : x.active flag) (held_ : offered x.policy x.memory) (fresh : Fresh base id_)
    (old : live x base clones flag) (no : x.allocate.1 = false)
    (first : First x 4 e) (opened : Opened id_ 1 e) (memory : e.mem = x.allocate.2)
    (state : (x.scope base clones ty id_).lent.ready load x.buffer flag h) :
    Guarantees p oracle (bindings.reclaim 1 false) e h (received journal x base clones flag load) := by
  apply given.reclaim opened fresh state
  intro k reached
  unfold received
  have eq : (e.bind (Recovery.result x.buffer) (SharedCell.dispose e.mem)).slots (delivered 1 false) = x.args :=
    first.bind.failed rfl
  rw [reached,old.kept,eq,memory]
  exact .denied enabled_ held_ no

theorem Workflow.collected (enabled_ : x.active flag) (made : offered x.policy x.memory) (fresh : Fresh base id_)
    (ok : x.allocate.1) (trace : journal x.prepared flag xs t d) (done_ : Lane.ended t d)
    (first : First x 6 e) (opened : Opened id_ 3 e) (results : e.values 0 = box (published t))
    (memory : e.mem = retire t)
    (state : (x.scope base clones ty id_).lent.ready load t.original d h) :
    Guarantees p oracle (bindings.reclaim 3 true) e h (received journal x base clones flag load) := by
  apply given.reclaim opened fresh state
  intro k reached
  unfold received
  have eq : (e.bind (Recovery.result t.original) (SharedCell.dispose e.mem)).slots (delivered 3 true) =
      x.finish t.original (some (published t)) := first.bind.complete rfl results
  rw [reached,eq,memory]
  exact .complete enabled_ made ok trace done_

end Vive.Core.Reference.Library.TaskGroup.Group
