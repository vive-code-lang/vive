-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Window

/-! # Progress of the hosted scheduler under a wait certificate

    At a live configuration, the next round of priorities offers
    an internal instruction or a provider request with an enabled
    modeled response. When the actual driver supplies enabled
    responses, a selected step executes and avoids both kinds
    of wait. Its priority may depend on the state. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Handles)
open Progress (Resources)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Routing (subtree)
open Fairness (Picks)
open External (Session History)

variable {contracts : Effects.Control.Contracts}
variable {σ : Type} {e : Session σ} {driver : Hosted.Driver σ} {rel : Relation σ} {host : σ}

def Responsive (e : Session σ) (driver : Hosted.Driver σ) (env : Handles) (resources : Resources)
    (i : Nat) (t : Task) (w : World) (host : σ) (contracts : Effects.Control.Contracts := Proc.providerEffect) :=
  ∀ {who a} (req : Hosted.Request e.program a), Picks i (path who) t → subtree (path who) t = some (.active a) →
    Enabled env resources who req contracts → ∃ out after, (External.describe req w).reply driver host = .ok (some out,after) ∧
      e.permits (External.describe req w) host (some out) after

def Answers (e : Session σ) (driver : Hosted.Driver σ) (i : Nat) (t : Task) (w : World) (host : σ) :=
  ∀ {r}, e.inspect i t w = .ok (t,w,some r) → ∃ out after, r.reply driver host = .ok (some out,after)

def Executes (e : Session σ) (driver : Hosted.Driver σ) (i : Nat) (t : Task) (w : World) (host : σ) :=
  Waiting.blocked e.cfg w.protocols t i = false ∧ Answers e driver i t w host ∧
    ∃ u z, History e driver t (w,host) [i] u z

theorem delivered (asked : e.inspect i t w = .ok (t,w,some r))
    (got : r.reply driver host = .ok (some out,after)) (allowed : e.permits r host (some out) after)
    (local_ : Waiting.blocked e.cfg w.protocols t i = false) : Executes e driver i t w host := by
  refine ⟨local_,?_⟩
  constructor
  · intro r seen; cases asked.symm.trans seen; exact ⟨out,after,got⟩
  · cases External.interaction asked with
    | @call _ _ k _ use_ =>
      refine ⟨(k (some out)).1,((k (some out)).2,after),.step ?_ ?_ .empty⟩
      · intro _ _ _ seen reply
        cases asked.symm.trans seen
        cases got.symm.trans reply
        exact allowed
      · rw [External.Session.step,use_,got]
        rfl

theorem internal (known : e.inspect i t w = .ok (u,v,none))
    (local_ : Waiting.blocked e.cfg w.protocols t i = false) : Executes e driver i t w host := by
  refine ⟨local_,?_⟩
  have absent : Answers e driver i t w host := by intro r seen; cases known.symm.trans seen
  refine ⟨absent,?_⟩
  cases External.interaction known with
  | local_ act =>
    refine ⟨_,_,.step ?_ (act driver host) .empty⟩
    intro _ _ _ seen _
    cases known.symm.trans seen

theorem Opportunity.executed (yes : Opportunity e env res i t w contracts) (ok : Responsive e driver env res i t w host contracts)
    (local_ : Waiting.blocked e.cfg w.protocols t i = false) : Executes e driver i t w host := by
  refine ⟨local_,?_⟩
  rcases yes with ⟨u,v,known⟩ | ⟨who,a,req,pick,here,asked,enabled⟩
  · exact (internal known local_).2
  · obtain ⟨out,after,got,allowed⟩ := ok req pick here enabled
    exact (delivered asked got allowed local_).2

variable {p : Checked} {plan : Plan p name src contracts} {env : Handles} {bond : σ → External.Credit}

theorem Plan.sweep (need : External.Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : rel host {}) (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (model : plan.models env rel bond driver cfg policy allow mem host ticks) (live_ : phase t = .live) (choices : Sweeps allowed t) :
    ∃ res, rel after res ∧ (∀ i, Waiting.blocked cfg w.protocols t i = false) ∧ ∃ i, allowed i ∧
      Opportunity (plan.worker.environment cfg policy allow bond) env res i t w contracts := by
  have m := Plan.simulates need begin ran model
  have code := known need ran
  have ready := (Fairness.initial need).after ran
  have local_ (i) := m.no_protocol_wait (cfg := cfg) (shared_ := w.protocols) (i := i) code
  obtain ⟨abstract,actual,run,map,same⟩ := m
  exact ⟨_,same,local_,opportunity run map code ready.valid live_ choices⟩

theorem Plan.offers (need : External.Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : rel host {}) (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (model : plan.models env rel bond driver cfg policy allow mem host ticks) (live_ : phase t = .live) (start : Nat) :
    ∃ res, rel after res ∧ ∃ i, window t start i ∧ Waiting.blocked cfg w.protocols t i = false ∧
      Opportunity (plan.worker.environment cfg policy allow bond) env res i t w contracts := by
  have safe := (Fairness.initial need).tree ran live_
  obtain ⟨res,same,local_,i,in_,yes⟩ := Plan.sweep need begin ran model live_ (window_sweeps safe start)
  exact ⟨res,same,i,in_,local_ i,yes⟩

theorem Plan.no_deadlock (need : External.Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : rel host {}) (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (model : plan.models env rel bond driver cfg policy allow mem host ticks) (live_ : phase t = .live) (start : Nat)
    (responds : ∀ i res, window t start i → rel after res →
      Responsive (plan.worker.environment cfg policy allow bond) driver env res i t w after contracts) :
    ∃ i, window t start i ∧ Executes (plan.worker.environment cfg policy allow bond) driver i t w after := by
  obtain ⟨_,same,i,in_,local_,call⟩ := Plan.offers need begin ran model live_ start
  exact ⟨i,in_,call.executed (responds _ _ in_ same) local_⟩

end ViveProofs.Concurrency.Blocking
