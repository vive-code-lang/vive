-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Dispatch

/-! The public entry creates its temporary token and
    buffer before submitting the group. Once submitted,
    the client returns its aggregate, including the branch
    offset on group refusal. Every exit restores the store. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Interleaving.CallTree (cut projectedOracle Waiting boundary)
open Interleaving.Hosted (Driver)
variable {c : Config} {x : Request c} {d : Driver σ} {load : σ → Store} {h k : Store}

def Plan.input (s : Plan src p q) (workers reject : UInt64) (m : Memory) (policy : RunPolicy) : Request s.c :=
  ⟨workers,reject,0,policy,m⟩

def Answer (x : Request c) (tag : Bool) (vals : Slots) (mem : Memory) :=
  if tag then ∃ ran, Prefix (x.output ran) vals ∧ Budgeted x ran mem
  else Prefix x.args vals ∧ Budget.Refused 1 x.mem mem

variable (s : Plan src p q) {x : Request s.c} (contract : Contract s.f x (projectedOracle d load))
  (wait : Waiting d load)

private theorem first_eq (x : Request s.c) (saved : Slots) :
    (first q).at q ((building x).save saved).view = Machine.frame q x.args := by
  change Machine.Frame.mk q 0 (Adapter.Env.slots _ (request.enter q.decl.locals.length)) = _
  rw [Adapter.Env.enter _ _ s.vacant]
  rfl

include contract wait

theorem Plan.started (fresh_ : h.tokens x.key = none)
    (exec : Exec d load p q s.entry_.point (building x) (opened h x.key false) stop mem k) :
    ResultOf x stop mem ∧ k = h := by
  cases tag : x.init.1
  · obtain ⟨out,rfl,kept⟩ := s.entry_.denied.returned (s := building x) s.f.release tag (contract.ports 0) fresh_ exec
    exact ⟨.inl ⟨out,Budget.denied (by decide) tag⟩,kept⟩
  · have reached := s.fill.ready (x := x) (contract.ports 0) tag exec
    obtain ⟨answer,restore⟩ := s.submit.calls fresh_ s.bad contract wait tag reached
    exact ⟨.inr answer,restore⟩

theorem Plan.returned (actual : Interleaving.CallTree.Returned d load p x.policy q x.args x.mem h out k) :
    ResultOf x (.returned out.ok out.slots) out.mem ∧ k = h := by
  have ran : Exec d load p q (first q) (building x) h (.returned out.ok out.slots) out.mem k := by
    refine ⟨#[],?_⟩
    unfold runs
    rw [first_eq s x]
    exact actual.caller s.plain
  obtain ⟨saved,reply,_,sent,resume_⟩ := s.entry_.new_.receive (s := building x) True.intro ran
  obtain ⟨mem,answer⟩ := s.f.fresh.created (contract.ports 0) sent
  rcases answer with ⟨no,shape,old⟩|⟨key,yes,shape,fresh_,now_⟩
  · have path := resume_ (building x) unused mem.symm rfl rfl rfl shape
    rw [no,old] at path
    obtain ⟨tail,go⟩ := path
    let t : Sample s.c .idle := ⟨(building x).save tail,True.intro⟩
    obtain ⟨_,eq,val,last,host⟩ := s.entry_.refused.output (x := t) go
    rw [last]
    exact ⟨.inl ⟨⟨_,eq,val⟩,Budget.unavailable⟩,host⟩
  · let y : Request s.c := {x with key}
    have same : ((building y).save saved).view.slots s.entry_.new_.call.pre.out =
        ((building x).save saved).view.slots s.entry_.new_.call.pre.out := by
      rw [s.entry_.init_]
      exact congrArg Machine.Frame.slots ((first_eq s y saved).trans (first_eq s x saved).symm)
    have path := resume_ (building y) live mem.symm rfl same rfl shape
    rw [yes,now_] at path
    exact s.started (x := y) (contract.move rfl) wait fresh_ path

theorem Plan.executed {root : Scheduler.Activation} {v : Scheduler.World}
    (stack : root.stack = []) (frame : root.frame = Machine.frame q x.args) (mem : v.memory = x.mem)
    (run_ : Interleaving.Hosted.run d p cfg x.policy (.active root) (v,before) ticks admit =
      .ok (.returned (.returned ok out_) grants banks,world,end_)) :
    Answer x ok out_ world.memory ∧ load end_ = load before := by
  have actual := Interleaving.CallTree.hosted wait stack frame run_
  rw [mem] at actual
  obtain ⟨cases_,last⟩ := s.returned contract wait actual
  refine ⟨?_,last⟩
  rcases cases_ with ⟨⟨_,eq,see⟩,cost⟩ | ⟨tag,⟨_,eq,see⟩,cost⟩
  · obtain ⟨rfl,rfl⟩ := Machine.Stop.returned.inj eq
    exact ⟨see,cost⟩
  · obtain ⟨rfl,rfl⟩ := Machine.Stop.returned.inj eq
    exact ⟨tag,see,cost⟩

end Vive.Core.Reference.Library.TaskGroup.Aggregate
