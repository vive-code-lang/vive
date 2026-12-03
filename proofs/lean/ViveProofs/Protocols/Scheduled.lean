-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.Observed
import ViveProofs.Protocols.Library

/-! A task group selected by the source compiler: its
    contracts refer only to requests and replies at actual
    prefixes of the supplied hosted schedule. -/
namespace ViveProofs.Protocols.Scheduled

open Vive.Core Reference
open Vive.Core.Reference.Interleaving.Hosted (Driver)
open Vive.Core.Reference.Interleaving.CallTree (Waiting projectedOracle)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency.External (Session Reached State observed reply_iff observed_run)
open Vive.Core.Reference.Library.TaskGroup (Store)
open Vive.Core.Reference.Library.TaskGroup.Group (Input)
open Vive.Core.Reference.Library.TaskGroup.Scheduled.Public (Contract Report)
open ViveProofs.Protocols.Library (Body ScheduledGroup)
open Scheduler (Task World Activation)
variable {d : Driver σ} {load : σ → τ} {session : Session σ} {task : Task} {s : State σ}

def replies (session : Session σ) (d : Driver σ) (load : σ → τ) (task : Task) (s : State σ) (ticks : List Nat) :
    Provider.Oracle τ := fun leaf args m h out k =>
  ∃ decl before after, decl.nativeLeaf = some leaf ∧ load before = h ∧ load after = k ∧
    Reached session d task s ticks ⟨decl,args,m⟩ before ∧ d decl args m before = .ok (some out,after)

def waits (session : Session σ) (d : Driver σ) (load : σ → τ) (task : Task) (s : State σ) (ticks : List Nat) :=
  ∀ decl args m h k, Reached session d task s ticks ⟨decl,args,m⟩ h → d decl args m h = .ok (none,k) → load h = load k

theorem projected : projectedOracle (observed session d task s ticks) load = replies session d load task s ticks := by
  funext leaf args m h out k
  apply propext
  constructor
  · rintro ⟨decl,nat,before,after,initial,last,raw⟩
    obtain ⟨sent,seen⟩ := reply_iff.mp raw
    exact ⟨decl,before,after,nat,initial,last,seen,sent⟩
  · rintro ⟨decl,before,after,nat,initial,last,seen,sent⟩
    exact ⟨decl,nat,before,after,initial,last,reply_iff.mpr ⟨sent,seen⟩⟩

theorem waiting (h : waits session d load task s ticks) : Waiting (observed session d task s ticks) load := by
  intro decl args m before after raw
  obtain ⟨sent,seen⟩ := reply_iff.mp raw
  exact (h _ _ _ _ _ seen sent).symm

def context (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (admit : Nat → Activation → Bool) : Session σ :=
  ⟨p,[],cfg,policy,admit,fun _ _ _ _ => True⟩

variable {x : Input} {load : σ → Store} (body : Body files root name ScheduledGroup)

/-- A completed public task group returns one of the checked
    allocation, recovery and indexed-result outcomes. Contracts
    concern the actual receive or suspension at each reached site. -/
theorem task_group {a : Activation} {w : World}
    (raw : Contract body.protocol.methods x
      (replies (context body.program cfg x.policy admit) d load (.active a) (w,before) ticks))
    (valid : body.protocol.methods.valid x.prepared)
    (paused : waits (context body.program cfg x.policy admit) d load (.active a) (w,before) ticks)
    (initial : Vive.Core.Reference.Library.TaskGroup.Group.live x (load before) clones flag) (outer : a.stack = [])
    (frame : a.frame = Machine.frame body.proc x.args) (memory : w.memory = x.memory)
    (run : Interleaving.Hosted.run d body.program cfg x.policy (.active a) (w,before) ticks admit =
      .ok (.returned (.returned ok slots) grants banks,v,after)) :
    ∃ out, Vive.Core.Reference.Library.Prefix out slots ∧
      Report body.protocol.methods x (load before) clones flag (.returned ok out) v.memory (load after) := by
  let e : Session σ := context body.program cfg x.policy admit
  have replay := observed_run (e := e) run
  rw [←projected] at raw
  exact body.protocol.plan.output (raw.service valid (waiting paused)) initial outer frame memory replay

def start (b : Body files root name kind) (args : Slots) (m : Memory) (seed : Nat) :=
  Scheduler.boot b.proc args (Vive.Runtime.Service.Grants.ofEntry b.proc.decl.capabilities.entry.model) m seed

def boot (body : Body files root name kind) (x : Input) (seed : Nat) :=
  start body x.args x.memory seed

theorem from_source
    (raw : Contract body.protocol.methods x (replies (context body.program cfg x.policy admit)
      d load (boot body x seed).1 ((boot body x seed).2,before) ticks))
    (valid : body.protocol.methods.valid x.prepared)
    (paused : waits (context body.program cfg x.policy admit) d load (boot body x seed).1 ((boot body x seed).2,before) ticks)
    (initial : Vive.Core.Reference.Library.TaskGroup.Group.live x (load before) clones flag)
    (run : Interleaving.Hosted.run d body.program cfg x.policy (boot body x seed).1 ((boot body x seed).2,before) ticks admit =
      .ok (.returned (.returned ok slots) grants banks,v,after)) :
    ∃ out, Vive.Core.Reference.Library.Prefix out slots ∧
      Report body.protocol.methods x (load before) clones flag (.returned ok out) v.memory (load after) :=
  task_group body raw valid paused initial rfl rfl rfl run

section Repeated
open Vive.Core.Reference.Library.TaskGroup.Repeated (batch items full)
open Vive.Core.Reference.Library.TaskGroup.Scheduled.Public (charged)
open ViveProofs.Protocols.Library (RepeatedGroup)

theorem repeatedGroup (b : Body files root name RepeatedGroup)
    (raw : Contract b.protocol.group_.methods x (replies (context b.program cfg x.policy admit)
      d load (boot b x seed).1 ((boot b x seed).2,before) ticks))
    (paused : waits (context b.program cfg x.policy admit) d load (boot b x seed).1 ((boot b x seed).2,before) ticks)
    (live : Vive.Core.Reference.Library.TaskGroup.Group.live x (load before) clones false)
    (jobs : x.jobs = batch n (items inputs counts))
    (run : Interleaving.Hosted.run d b.program cfg x.policy (boot b x seed).1 ((boot b x seed).2,before) ticks admit =
      .ok (.returned (.returned true slots) grants banks,v,after)) :
    Vive.Core.Reference.Library.Prefix (full x (b.protocol.task.output inputs counts)) slots ∧ load after = load before ∧
      {v.memory with arenas := x.memory.arenas} = charged x false ∧
      (x.memory.arenas[x.pool]? = none → ∀ i : Nat, v.memory.arenas[i]? = x.memory.arenas[i]?) := by
  let e : Session σ := context b.program cfg x.policy admit
  rw [←projected] at raw
  exact b.protocol.executed raw (waiting paused) live jobs rfl rfl rfl (observed_run (e := e) run)

end Repeated

section Preserving
open Vive.Core.Reference.Library.TaskGroup.Preserving (job Observed)
open ViveProofs.Protocols.Library (PreservingGroup)

theorem preservingGroup (b : Body files root name PreservingGroup)
    (raw : Contract b.protocol.group_.methods x (replies (context b.program cfg x.policy admit)
      d load (boot b x seed).1 ((boot b x seed).2,before) ticks))
    (paused : waits (context b.program cfg x.policy admit) d load (boot b x seed).1 ((boot b x seed).2,before) ticks)
    (live : Vive.Core.Reference.Library.TaskGroup.Group.live x (load before) clones flag)
    {xs : Array UInt64} (jobs : x.jobs = xs.map job)
    (run : Interleaving.Hosted.run d b.program cfg x.policy (boot b x seed).1 ((boot b x seed).2,before) ticks admit =
      .ok (.returned (.returned true slots) grants banks,v,after)) :
    Observed b.protocol x xs (load before) clones flag slots (load after) := by
  let e : Session σ := context b.program cfg x.policy admit
  rw [←projected] at raw
  exact b.protocol.executed raw (waiting paused) live jobs rfl rfl rfl (observed_run (e := e) run)

end Preserving

section Aggregate
open Vive.Core.Reference.Library.TaskGroup

theorem aggregate (b : Body files root name Library.Aggregate) (workers reject : UInt64)
    (raw : Aggregate.Contract b.protocol.f (b.protocol.input workers reject m policy)
      (replies (context b.program cfg policy admit) d load (start b (Aggregate.args workers reject) m seed).1
        ((start b (Aggregate.args workers reject) m seed).2,h) ticks))
    (paused : waits (context b.program cfg policy admit) d load (start b (Aggregate.args workers reject) m seed).1
      ((start b (Aggregate.args workers reject) m seed).2,h) ticks)
    (run : Interleaving.Hosted.run d b.program cfg policy (start b (Aggregate.args workers reject) m seed).1
      ((start b (Aggregate.args workers reject) m seed).2,h) ticks admit = .ok (.returned (.returned ok out) grants banks,v,k)) :
    Aggregate.Answer (b.protocol.input workers reject m policy) ok out v.memory ∧ load k = load h := by
  let e : Session σ := context b.program cfg policy admit
  rw [←projected] at raw
  exact b.protocol.executed raw (waiting paused) rfl rfl rfl (observed_run (e := e) run)

end Aggregate

section Checksum
open Vive.Core.Reference.Library.TaskGroup

theorem checksum (b : Body files root name Library.Checksum) (n workers rounds : UInt64)
    (raw : Checksum.Contract b.protocol (b.protocol.input n workers rounds m policy)
      (replies (context b.program cfg policy admit) d load (start b (Checksum.args n workers rounds) m seed).1
        ((start b (Checksum.args n workers rounds) m seed).2,h) ticks))
    (paused : waits (context b.program cfg policy admit) d load (start b (Checksum.args n workers rounds) m seed).1
      ((start b (Checksum.args n workers rounds) m seed).2,h) ticks)
    (run : Interleaving.Hosted.run d b.program cfg policy (start b (Checksum.args n workers rounds) m seed).1
      ((start b (Checksum.args n workers rounds) m seed).2,h) ticks admit = .ok (.returned (.returned ok out) grants banks,v,k)) :
    let x := b.protocol.input n workers rounds m policy
    Vive.Core.Reference.Library.Prefix (Checksum.slots x ok) out ∧ Checksum.storage x ok v.memory ∧ load k = load h := by
  let e : Session σ := context b.program cfg policy admit
  rw [←projected] at raw
  exact b.protocol.executed raw (waiting paused) rfl rfl rfl rfl (observed_run (e := e) run)

end Checksum

section Cooperative
open Vive.Core.Reference.Library.Cancellation (Registry)
open Vive.Core.Reference.Library.TaskPair.Cooperative (inputs_ Receipt Certificate)
variable {tokens : σ → Registry}

def fork (b : Body files root name Certificate) (key left right : UInt64) (m : Memory) (seed : Nat) :=
  start b (inputs_ key left right) m seed

theorem pair (b : Body files root name Certificate)
    (raw : Vive.Core.Reference.Library.TaskPair.Contract b.program (replies (context b.program cfg policy admit)
      d tokens (fork b key left right m seed).1 ((fork b key left right m seed).2,h) ticks))
    (paused : waits (context b.program cfg policy admit) d tokens (fork b key left right m seed).1
      ((fork b key left right m seed).2,h) ticks) (alive : tokens h key = some ⟨refs,bits⟩)
    (run : Interleaving.Hosted.run d b.program cfg policy (fork b key left right m seed).1
      ((fork b key left right m seed).2,h) ticks admit = .ok (.returned (.returned ok out) grants banks,v,k)) :
    ∃ xs, Receipt b.protocol.linked key left right refs bits m (tokens h) ⟨ok,out,v.memory⟩ (tokens k) xs := by
  let e : Session σ := context b.program cfg policy admit
  have replay := observed_run (e := e) run
  rw [←projected] at raw
  exact b.protocol.linked.executed raw (waiting paused) alive rfl rfl replay

open Vive.Core.Reference.Library.TaskPair

def startClient (b : Body files root name Client.Plan) (input_ : UInt64) (m : Memory) (seed : Nat) :=
  start b (Client.args input_) m seed

theorem pairClient (b : Body files root name Client.Plan)
    (raw : Vive.Core.Reference.Library.TaskPair.Contract b.program (replies (context b.program cfg policy admit)
      d tokens (startClient b input_ m seed).1 ((startClient b input_ m seed).2,h) ticks))
    (paused : waits (context b.program cfg policy admit) d tokens (startClient b input_ m seed).1
      ((startClient b input_ m seed).2,h) ticks)
    (run : Interleaving.Hosted.run d b.program cfg policy (startClient b input_ m seed).1
      ((startClient b input_ m seed).2,h) ticks admit = .ok (.returned (.returned ok out) grants banks,v,k)) :
    Client.Post b.protocol (tokens h) m input_ (.returned ok out) v.memory (tokens k) := by
  let e : Session σ := context b.program cfg policy admit
  have replay := observed_run (e := e) run
  rw [←projected] at raw
  exact b.protocol.executed raw (waiting paused) rfl rfl replay

end Cooperative

end ViveProofs.Protocols.Scheduled
