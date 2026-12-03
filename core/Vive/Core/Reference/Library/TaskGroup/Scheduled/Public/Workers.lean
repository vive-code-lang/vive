-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Selection
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Resident

/-! Transfer the settled team into the public caller's
    work journal. Its returned result arena is exactly
    the one observed during the worker invocation. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Public

open Interleaving.CallTree (Chain Selection serial select? projectedOracle)
open Interleaving.Hosted (Driver)
open Dialogue (Method)
open Inventory (Scene)
variable {d : Driver σ} {load : σ → Store} {l : Group.Linked source p q}
  {f : Method p dst} {r t : Claim.Request}

theorem physical (service : ProviderEffects d load) (history : Chain d load policy m h log n k) :
    Effects m h (observe.log log) n k := by
  induction history with
  | nil => exact .nil
  | operation act _ ih => exact (effectOf act).append ih
  | answer sent _ ih =>
    obtain ⟨a,b,rfl,rfl,reply⟩ := sent
    exact (service.reply reply).append ih

def Written (f : Method p dst) (count : UInt64) : Group.Journal (List Mark) := fun r flag xs t final_ =>
  ∃ scope host scene, TeamLog f scope.id r.policy r.pool count xs ∧ Settlement f scope r flag xs t.memory host scene ∧
    t.pool = r.pool ∧ t.capacity = r.capacity ∧ t.policy = r.policy ∧ t.jobs = scene.jobs ∧ final_ = scene.flag

def remaining (r : Claim.Request) (mem : Memory) (s : Scene) (h : s.jobs = r.jobs.extract 0 s.jobs.size) :=
  {r with
    memory := mem
    jobs := s.jobs
    fits := by
      have size := congrArg Array.size h
      simp only [Array.size_extract,Nat.sub_zero] at size
      have fits := r.fits
      omega}

private theorem stopped (h : Inventory.Collected f r flag scene) :
    Lane.ended (remaining r mem scene h.unstarted) scene.flag := by
  cases tag : scene.flag
  · right
    have eq := h.complete tag
    simp [Claim.Request.ok,Claim.Request.more,remaining,eq]
  · left; rfl

private theorem fresh (x : Group.Input) : Inventory.Fresh x.prepared := by
  simp [Inventory.Fresh,Group.Input.prepared,Group.Input.pending]

def result (l : Group.Linked source p q) (x : Group.Input) := Written l.dispatch.lane.method x.lanes

theorem Plan.work {x : Group.Input} {u : Scope} (s : Plan l) (sup : Publication p d)
    (valid : l.valid x.prepared)
    (provide : ProviderEffects d load) (ready : u.ready id x.buffer flag before)
    (ran : Interleaving.CallTree.Returned d load p x.policy l.workers.proc (Workers.actual u x.pool x.lanes)
        x.pending before out after) :
    Group.Worked (result l x) u x flag (.returned out.ok out.slots) out.mem after id := by
  obtain ⟨record_,accepted,chain_⟩ := ran
  have self_ : Machine.findProc p l.workers.proc.decl.name = .ok l.workers.proc := by
    rw [Provider.Calls.name_of l.workers.selected]; exact l.workers.found
  have old := resident_ ready (f := l.dispatch.lane.method) ⟨x.prepared,rfl,valid⟩
  have sequence := physical provide chain_
  obtain ⟨ok,seen,log⟩ := s.workers.checked sup self_ old (accepted.observe observe) sequence
  obtain ⟨scene,done_⟩ := log.settled (fresh x) ready sequence
  let t := remaining x.prepared out.mem scene done_.unstarted
  refine ⟨⟨out.slots,by rw [ok],seen⟩,observe.log record_,t,scene.flag,?_,stopped done_.toCollected,done_.retired,rfl,rfl,rfl⟩
  exact ⟨u,after,scene,log,done_,rfl,rfl,rfl,rfl,rfl⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
