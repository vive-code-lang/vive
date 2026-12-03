-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Workers

/-! Replay the prepared task_group entry across its actual
    synchronous calls and the entire scheduled worker
    tree. Its final state includes recovery of the queue. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Public

open Interleaving.CallTree (Chain Selection serial select? projectedOracle)
open Interleaving.Hosted (Driver)
open Dialogue (Method)
open Inventory (Scene)
variable {d : Driver σ} {load : σ → Store} {l : Group.Linked source p q}
  {f : Method p dst} {r t : Claim.Request}

open Interleaving.CallTree (cut)
open Dialogue (visible)
variable {x : Group.Input} (s : Plan l) (port_ : Service l x d load)
include s port_

theorem Plan.rule : Group.Workflow (Interleaving.CallTree.boundary p) (cut d load p x.policy) id
    (bindings l) l.element (result l x) True x where
  queried := by
    intro policy m h stop mem k clones flag live ran
    exact port_.ports.queried live (ordinary (f := l.query.toMethod) s.query l.query.ordinary ran)
  opened := by
    intro h stop mem k clones flag live ran
    exact port_.ports.opened live (ordinary s.create l.opens ran)
  recovered := by
    intro base clones id_ jobs flag policy m h stop mem k u ready ran
    exact port_.ports.workflow.recovered ready (ordinary s.recover l.closes ran)
  performed := by
    intro base clones id_ flag h stop mem k u _ ready ran
    obtain ⟨ok,slots,rfl,tree⟩ := child l.dispatch.body.local_ ran
    exact s.work (u := u) port_.published port_.valid port_.effects ready tree

abbrev Report (l : Group.Linked source p q) (x : Group.Input) := Group.Report (result l x) x

theorem Plan.result (initial_ : Group.live x before clones flag)
    (source_ : Interleaving.CallTree.Returned d load p x.policy q x.args x.memory before out after) :
    Report l x before clones flag (visible 4 (.returned out.ok out.slots)) out.mem after := by
  have call_ := source_.caller s.caller
  have valid := (s.rule port_).run True.intro initial_
  have returns : Dialogue.Returned (Interleaving.CallTree.boundary p) (cut d load p x.policy) q (Group.inputs 0)
      x.env before (visible 4 (.returned out.ok out.slots)) out.mem after := by
    unfold Dialogue.Returned
    rw [l.cert.arity]
    exact ⟨_,call_,rfl⟩
  exact valid.holds ((Dialogue.dialogue_sound s.body valid.supplied).mp returns)

theorem Plan.executed (initial_ : Group.live x (load before) clones flag)
    {a : Scheduler.Activation} {w : Scheduler.World} (outer : a.stack = [])
    (initialFrame : a.frame = Machine.frame q x.args) (memory : w.memory = x.memory)
    (run_ : Interleaving.Hosted.run d p cfg x.policy (.active a) (w,before) fuel admit =
      .ok (.returned (.returned tag slots) grants banks,v,after)) :
    Report l x (load before) clones flag (visible 4 (.returned tag slots)) v.memory (load after) := by
  have tree := Interleaving.CallTree.hosted port_.effects.wait outer initialFrame run_
  rw [memory] at tree
  exact s.result port_ initial_ tree

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
