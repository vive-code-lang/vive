-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import ViveProofs.Concurrency.Blocking.Steps
import ViveProofs.Concurrency.Blocking.Opportunity
import ViveProofs.Concurrency.Fairness.Service

/-! # The effect execution induced by an actual schedule

    The relation between the driver and the modeled resources is
    threaded through the actual selected requests. Local steps,
    dispatch refusals and joins take the corresponding transitions
    in the wait analysis. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Handles Execution)
open External (Needs Credit Session History)
open Runnable (boot)

variable {contracts : Effects.Control.Contracts}
variable {σ : Type} {p : Checked} {driver : Hosted.Driver σ} {rel : Relation σ}

structure Plan (p : Checked) (name : String) (src : Program := p.declarations)
    (contracts : Effects.Control.Contracts := Proc.providerEffect) where
  worker : External.Plan p name src
  effects : Effects.Control.Certificate p name contracts

theorem Plan.root (plan : Plan p name src contracts) : plan.effects.proc = plan.worker.root :=
  Except.ok.inj (plan.effects.found.symm.trans (procedure plan.worker.resolved))

def Contacts (rule : Rule p σ) (e : Session σ) (driver : Hosted.Driver σ) (t : Task) (s : External.State σ) (ticks : List Nat) :=
  ∀ {before i rest u z}, ticks = before++i::rest → e.run driver t s before = .ok (u,z) →
    OnCall rule driver [] i u z.1 z.2

abbrev Models (cert : Effects.Control.Certificate p name contracts) (env : Handles) (rel : Relation σ)
    (e : Session σ) (driver : Hosted.Driver σ) (t : Task) (s : External.State σ) (ticks : List Nat) :=
  Contacts (models cert env rel) e driver t s ticks

private theorem Models.tail (h : Models cert env rel e driver t s (i::rest)) (take : e.step driver i t s = .ok (u,z)) :
    Models cert env rel e driver u z rest := by
  intro xs j ys v w eq move
  exact h (before := i::xs) (rest := ys) (by simp [eq]) (by rw [External.Session.next,take]; exact move)

def Matched (cert : Effects.Control.Certificate p name contracts) (env : Handles) (rel : Relation σ) (t : Task) (host : σ) :=
  ∃ w v, Execution cert env w v ∧ Aligned [] t v ∧ rel host v.resources

variable {plan : Plan p name src contracts} {env : Handles} {bond : σ → Credit} {host : σ}

theorem initial (need : Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : rel host {}) : Matched plan.effects env rel (boot plan.worker.root env.inputs mem).1 host := by
  have size : env.inputs.size = plan.effects.proc.decl.args.length := plan.root ▸ need.1.arity
  obtain start := Execution.start (cert := plan.effects) size
  generalize h : (Effects.Control.network p plan.effects.proc contracts).initial = first at start
  rw [plan.root] at start
  obtain ⟨init,ok⟩ : ∃ init, (boot plan.worker.root env.inputs mem).1 = Task.active init ∧
      live init = ⟨Reference.Machine.frame plan.worker.root env.inputs,[]⟩ := ⟨_,rfl,rfl⟩
  rw [←ok.2] at start
  rw [ok.1]
  exact ⟨_,_,start,entry init,begin⟩

theorem Matched.follow {s : External.State σ}
    (need : Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (front : plan.worker.history bond driver cfg policy allow env.inputs mem host before t s.1 s.2)
    (state : Matched plan.effects env rel t s.2)
    (more : History (plan.worker.environment cfg policy allow bond) driver t s ticks u z)
    (corresponds : Models plan.effects env rel (plan.worker.environment cfg policy allow bond) driver t s ticks) :
    Matched plan.effects env rel u z.2 := by
  induction more generalizing before with
  | empty => exact state
  | step ok ran _ ih =>
    obtain ⟨abstract,actual,model,map,host_⟩ := state
    have code := known need front
    have safe := (Fairness.initial need).tree front
    obtain ⟨res,reply,w,v,next,eq,patch⟩ := turn_step model map code safe host_
      (contract_holds (corresponds (before := []) rfl rfl) ok) ran
    exact ih (front.append (.step ok ran .empty)) ⟨w,v,next,patch.aligned,eq ▸ reply⟩ (corresponds.tail ran)

abbrev Plan.models (plan : Plan p name src contracts) (env : Handles) (rel : Relation σ) (bond : σ → Credit) (driver : Hosted.Driver σ)
    (cfg : Vive.Runtime.Service.RunOptions) (policy : RunPolicy) (allow : External.Admission) (mem : Reference.Memory) (host : σ) :=
  Models plan.effects env rel (plan.worker.environment cfg policy allow bond) driver (boot plan.worker.root env.inputs mem).1
    ((boot plan.worker.root env.inputs mem).2,host)

theorem Plan.simulates (need : Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : rel host {}) (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (model : plan.models env rel bond driver cfg policy allow mem host ticks) :
    Matched plan.effects env rel t after :=
  Matched.follow need .empty (initial need begin) ran model

end ViveProofs.Concurrency.Blocking
