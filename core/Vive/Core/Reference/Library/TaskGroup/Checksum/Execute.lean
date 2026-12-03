-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Dispatch

/-! A complete hosted execution of the selected checksum
    client restores the provider store. It returns the
    weighted sum of the actual task iterates or preserves
    its inputs, with all temporary capacity retired. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Interleaving.CallTree (cut projectedOracle Waiting boundary)
open Interleaving.Hosted (Driver)
variable {d : Driver σ} {load : σ → Store} {x : Request} {h k : Store}
  (s : Plan src p q) (contract : Contract s x (projectedOracle d load))
  (wait : Waiting d load) (term : x.step = s.term)

def Plan.input (s : Plan src p q) (n w r : UInt64) (m : Memory) (policy : RunPolicy) : Request :=
  ⟨n,w,r,0,s.term,policy,m⟩

include s in
private theorem first_ (x : Request) : (first q).at q (env x.start) = Machine.frame q x.args := by
  change Machine.Frame.mk q 0 ((env x.start).slots (Checksum.input.enter q.decl.locals.length)) = _
  rw [Adapter.Env.enter _ _ s.vacant]
  rfl

include contract wait term
theorem Plan.caller (ran : Interleaving.CallTree.Returned d load p x.policy q x.args x.mem h reply k) :
    ReturnedAs x h (.returned reply.ok reply.slots) reply.mem k := by
  have local_ := ran.caller s.linear_
  rw [←first_ s x] at local_
  obtain ⟨out,after,sent,resume_⟩ := s.create.call.replies (x := x.start) local_
  rw [s.create.memory_] at sent
  obtain ⟨mem,seen⟩ := s.methods.fresh.created (contract.ports 0) sent
  rcases seen with ⟨no,shape,old⟩|⟨key,yes,shape,fresh,now_⟩
  · have reach := resume_ (env x.start) s.create.call.pre.out unused rfl rfl shape
    rw [no,mem,old] at reach
    obtain ⟨_,eq,val,last,host⟩ := s.refused.output (x := x.start) reach
    rw [last]
    exact ⟨host,false,⟨_,eq,val⟩,unavailable⟩
  · let y := {x with key}
    have same : (env y.start).slots s.create.call.pre.out = (env x.start).slots s.create.call.pre.out := by
      rw [s.entry_]
      have a := (first_ s y).trans (first_ s x).symm
      exact congrArg Machine.Frame.slots a
    have reach := resume_ (env y.start) s.create.call.pre.out tokenArgs same rfl shape
    rw [yes,mem,now_] at reach
    exact s.started (x := y) (contract.move rfl) wait term fresh reach

theorem Plan.executed {root : Scheduler.Activation} {v : Scheduler.World}
    (stack : root.stack = []) (frame : root.frame = Machine.frame q x.args) (mem : v.memory = x.mem)
    (run_ : Interleaving.Hosted.run d p cfg x.policy (.active root) (v,before) ticks admit =
      .ok (.returned (.returned ok out_) grants banks,world,after)) :
    Prefix (slots x ok) out_ ∧ storage x ok world.memory ∧ load after = load before := by
  have actual := Interleaving.CallTree.hosted wait stack frame run_
  rw [mem] at actual
  obtain ⟨host,_,⟨_,eq,visible_⟩,memory_⟩ := s.caller contract wait term actual
  obtain ⟨rfl,rfl⟩ := Machine.Stop.returned.inj eq
  exact ⟨visible_,memory_,host⟩

end Vive.Core.Reference.Library.TaskGroup.Checksum
