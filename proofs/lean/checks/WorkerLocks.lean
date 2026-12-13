-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Concurrency.Blocking.Delegation
import ViveProofs.Concurrency.Locking.Cells

/-! Both workers contend for one lock. The first acquisition makes
    the other worker wait. The release lets both finish. Replacing
    it with a second acquisition strands both actors for every
    schedule and violates the declared progress promise. -/
open Vive.Core Reference Interleaving
open ViveProofs.Concurrency
open Scheduler (Task World)

private def source := "extern c threadsafe fn acquire id:word wait:word = lock_acquire effect lock.acquire@id:wait
extern c threadsafe fn release id:word = lock_release effect lock.release@id

proc job in id:word ok = err =
  locals wait:word
  set wait 1
  call acquire id wait ?
  call release id ?
  return ok
end

pub proc run deadlock_free in id:word ok = err = !{spawn}
  locals copy:word
  set copy id
  parallel job id | job copy -> done failed failed failed failed
done:
  return ok
failed:
  return err
end"

private def driver : Hosted.Driver Bool := fun d args mem held => do
  let answer : Effect := ⟨true,args,mem⟩
  match d.name with
  | "acquire" => if held then return (none,true) else return (some answer,true)
  | "release" => return (some answer,false)
  | name => throw ("unknown lock operation " ++ name)

private def Paused (p : Checked) (i : Nat) (t : Task) (w : World) :=
  Hosted.step driver p {} {} i (w,true) t = .ok (t,w,true)

private theorem paused (seen : External.inspect p {} {} i w t = .ok (u,v,some r))
    (name : r.declaration.name = "acquire") : Paused p i t w := by
  cases External.interaction seen with
  | call issued use_ =>
    have wait : r.reply driver true = .ok (none,true) := by simp [External.Request.reply,driver,name]; rfl
    unfold Paused
    rw [use_,wait]
    simp [Except.map,External.applied,issued.suspended]

private def pause? (p : Checked) (i : Nat) (t : Task) (w : World) : Option (PLift (Paused p i t w)) :=
  match hit : External.inspect p {} {} i w t with
  | .ok (_,_,some r) => if name : r.declaration.name = "acquire" then some ⟨paused hit name⟩ else none
  | _ => none

private def Frozen (p : Checked) (t : Task) (w : World) :=
  ∀ ticks, Hosted.run driver p {} {} t (w,true) ticks = .ok (t,w,true)

private theorem frozen (left : Paused p 0 (.active x) w) (right : Paused p 0 (.active y) w) :
    Frozen p (.joining a f cut (.active x) (.active y)) w := by
  simp only [Paused,Hosted.step,Scheduler.visit] at left right
  have step (i : Nat) : Paused p i (.joining a f cut (.active x) (.active y)) w := by
    simp only [Paused,Hosted.step,Scheduler.visit,left,right,bind,Except.bind,pure,Except.pure,ite_self]
  intro ticks
  induction ticks with
  | nil => rfl
  | cons i tail ih => rw [Hosted.run,step i]; exact ih

private def freeze? (p : Checked) (w : World) : (t : Task) → Option (PLift (Frozen p t w))
  | .joining _ _ _ (.active left) (.active right) => do
    let l ← pause? p 0 (.active left) w
    let r ← pause? p 0 (.active right) w
    return ⟨frozen l.down r.down⟩
  | _ => none

private def Finished (p : Checked) (t : Task) (w : World) :=
  ∃ slots held banks store, Hosted.run driver p {} {} t (w,true) (List.range' 5 8) =
    .ok (.returned (.returned true slots) held banks,store,false)

private def release? (p : Checked) (w : World) (t : Task) : Option (PLift (Finished p t w)) :=
  match run : Hosted.run driver p {} {} t (w,true) (List.range' 5 8) with
  | .ok (.returned (.returned true _) _ _,_,false) => some ⟨_,_,_,_,run⟩
  | _ => none

private def witness (p : Checked) (root : CheckedProc) (post : Task → World → Prop) : Prop :=
  let (t,w) := Runnable.boot root #[some (.word 7)] {}
  ∃ u v, Hosted.run driver p {} {} t (w,false) (List.range 5) = Except.ok (u,v,true) ∧ Paused p 5 u v ∧ post u v

private def probe (p : Checked) (root : CheckedProc) {post : Task → World → Prop}
    (test : (w : World) → (t : Task) → Option (PLift (post t w))) : Option (PLift (witness p root post)) :=
  let start := Runnable.boot root #[some (.word 7)] {}
  match ran : Hosted.run driver p {} {} start.1 (start.2,false) (List.range 5) with
  | .ok (u,v,true) => do
    let pending ← pause? p 5 u v
    let status ← test v u
    return ⟨u,v,ran,pending.down,status.down⟩
  | _ => none

private def compile (text : String) : Result Checked := do
  let p ← Vive.Compiler.fromSource text
  return (← p.prepareRoots "run").1

run_cmd
  let p ← IO.ofExcept (compile source)
  let plan ← IO.ofExcept (Blocking.certify p "run")
  unless (probe p plan.worker.root (release? p)).isSome do
    throwError "expected the second worker to wait at tick 5 and the join to finish after 13 ticks"

  let circular := source.replace "call release id ?" "call acquire id wait ?"
  if (compile circular).isOk then throwError "admitted a circular wait under deadlock_free"
  let raw ← IO.ofExcept (compile (circular.replace " deadlock_free" ""))
  let q ← IO.ofExcept (raw.procedure "run")
  unless (probe raw q (freeze? raw)).isSome do throwError "expected the double acquisition to strand both workers"
  if (Blocking.certify raw "run").isOk || (Locking.certify raw "run").isOk then throwError "certified a permanently suspended lock pair"

  for (file,name) in [("std/tests/sync/lock.vive","after_error"), ("std/tests/sync/stop.vive","cancel_join"),
      ("std/tests/sync/destinations.vive","contest"), ("bench/concurrency/owned-channel/join.vive","burst")] do
    let files ← Vive.Source.load ("../../core/" ++ file)
    discard <| IO.ofExcept (Blocking.certifyFiles files name)

  -- The task group and the store invoke recursive workers. Lock
  -- ownership returns through their ordinary call continuations.
  for (file,name) in [("bench/concurrency/destinations/group.vive","group"), ("std/tests/sync/tasks.vive","grouped"),
      ("std/tests/sync/store.vive","workers"), ("std/tests/sync/store.vive","run")] do
    let files ← Vive.Source.load ("../../core/" ++ file)
    discard <| IO.ofExcept (Locking.Cells.certifyFiles files name)

  -- The mobile channel carries files. Its send and receive follow
  -- the declared channel policy; opening and finishing a file
  -- requires service from the opaque file provider.
  let files ← Vive.Source.load "../../core/bench/concurrency/mobile-buffer/client.vive"
  discard <| IO.ofExcept (Blocking.certifyFiles files "files" (Blocking.supplement ["open_raw","finish_raw"]))
  if (Blocking.certifyFiles files "files" (Blocking.supplement ["open_raw"])).isOk then
    throwError "file channel progress requires service at finish_raw"

  -- A courier transports the receiving endpoint for a second queue.
  -- The sender's payload determines which opening the endpoint names.
  let source ← Vive.Source.load "../../core/bench/concurrency/typed-wire/delegate_receiver.vive"
  let program ← IO.ofExcept (Vive.Compiler.fromFiles source)
  let (net,_) ← IO.ofExcept (program.prepareRoots "net")
  let checked ← IO.ofExcept (Blocking.Delegation.certify net "net")
  let scope := source.names.getD source.texts.head!.1 {}
  let symbol := fun name => scope.nominals.getD name name
  let label := symbol "WireReceiver" ++ "<" ++ symbol "WireStep" ++ "<" ++
    symbol "Payload" ++ ",word," ++ symbol "WireEnd" ++ ">>"
  unless checked.names.lookup label matches some (.one (.cons (.atom (.fresh _)) .opaque)) do
    throwError "missing origin for the transported receiving endpoint"
  let wrong := [(label,Blocking.Delegation.endpoint [])]
  if (Blocking.certify net "net" (Blocking.Delegation.carrying Proc.providerEffect wrong)).isOk then
    throwError "admitted a forged opening for the mobile endpoint"
