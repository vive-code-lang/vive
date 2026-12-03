-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Round

/-! After the queue is released, the selected task consumes the
    claimed job. A failed task signals its original token and
    forwards the actual error as the settlement payload. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Claim (Request)
open SharedCell (acquired restored)
open Dialogue (Env)
open Dialogue.Scheduled (call prior)
open Interleaving.Hosted (Driver)
variable {f : Dialogue.Method p dst} {d : Driver σ} {l : Lane.Linked prog p q} {id : Lane.Handles}
  {r : Request} {e : Env} (s : Pass l) (a : Publication p d)

abbrev Phase (f : Dialogue.Method p dst) (d : Driver σ) (id : Lane.Handles) (r : Request)
    (pre : List Mark) (body : Dialogue.Script) (e : Env) :=
  Follows d p r.policy body e (prior (Round f id r.policy r.pool) pre)

private theorem accepted (first : e.values (n+5) = id.args r.pool)
    (got : Prefix r.obtained (e.values (n+2))) (restored_ : Prefix (restored id.queue) (e.values (n+1)))
    (result : Prefix (Lane.worked ok v) (e.values n)) (more_ : r.more) (valid : Lane.Accepts (Lane.suitable f) r) (task : Computed f r.policy r.item ok v) :
    Phase f d id r (performing id r ok) (Lane.settleResult n ok) e := by
  change Round f id r.policy r.pool (_ ++ []) false (e.slots _)
  rw [List.append_nil,Lane.assembled first got restored_ result]
  exact .work ⟨r,rfl,valid⟩ more_ task

include s a

theorem Pass.perform (first : e.values 4 = id.args r.pool) (claimed : Prefix r.obtained (e.values 1))
    (held : Prefix (restored id.queue) (e.values 0)) (more_ : r.more) (valid : Lane.Accepts (Lane.suitable l.method) r) :
    Phase l.method d id r (began id r) l.loop.bindings.perform e := by
  intro xs ok slots run
  rw [Lane.removed claimed,call l.method l.worker.toWorker.plain] at run
  obtain ⟨rfl,v,work,task⟩ := s.methods.task.run quiet (valid _ _ (r.selected more_)) run
  refine ⟨Lane.workProfile work,?_⟩
  cases ok
  · intro xs ok out run
    rw [Lane.kept (n := 5) (e := e.bind slots e.mem) first] at run ⊢
    rw [call l.request.toMethod l.request.ordinary] at run
    obtain ⟨rfl,token,rfl⟩ := signalled a l.request s.methods.request run
    exact ⟨Lane.checkProfile token,accepted (d := d) (n := 1) first claimed held work more_ valid task⟩
  · exact accepted (d := d) (n := 0) first claimed held work more_ valid task

theorem Pass.unchanged (queue : Prefix (acquired id.queue r.original) (e.values n))
    (first : e.values (n+1) = id.args r.pool) (valid : Lane.Accepts (Lane.suitable l.method) r) (why : Skipped r w letters) :
    Phase l.method d id r (takeArgs id r w ++ letters) (l.loop.bindings.stop n) e := by
  intro log ok slots run
  rw [Lane.support queue,call l.unlock.toMethod l.unlock.ordinary] at run
  obtain ⟨rfl,gave,rfl⟩ := unlock l.unlock s.methods.unlock (a.sends l.unlock.binding rfl) run
  refine ⟨SharedCell.Edit.unlockProfile gave,?_⟩
  change Round l.method id r.policy r.pool (stopped id r w letters) true ((e.bind slots e.mem).slots _)
  rw [Lane.returnedArgs (e := e.bind slots e.mem) (n := n+2) gave first]
  exact .done ⟨r,rfl,valid⟩ why

theorem Pass.picked (queue : Prefix (acquired id.queue r.original) (e.values 2))
    (first : e.values 3 = id.args r.pool) (claimed : Prefix r.obtained (e.values 0)) (more_ : r.more)
    (valid : Lane.Accepts (Lane.suitable l.method) r) :
    Phase l.method d id r (takeArgs id r 0 ++ [.claim r.pool r.index true])
      (.call l.loop.bindings.unlock #[Dialogue.itemAt 2 1,Dialogue.itemAt 0 0,.vacant] Lane.unlock
        l.loop.bindings.perform l.loop.bindings.perform) e := by
  intro xs ok slots run
  rw [Lane.surrender queue claimed,call l.unlock.toMethod l.unlock.ordinary] at run
  obtain ⟨rfl,returned_,rfl⟩ := unlock l.unlock s.methods.unlock (a.sends l.unlock.binding rfl) run
  exact ⟨SharedCell.Edit.unlockProfile returned_,s.perform a first claimed returned_ more_ valid⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
