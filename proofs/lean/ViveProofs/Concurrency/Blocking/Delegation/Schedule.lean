-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Delegation.Contract

/-! # Delegated identity at a receiving instruction

    Start with empty mailboxes. The control history, concrete
    caller frames and the contents awaiting delivery correspond
    throughout every prefix with the declared transfers. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

namespace Delegation
open Effects.Control (Contracts Handles Thread)
open Reference.Interleaving

open External (Needs Credit)
open Runnable (boot)
open Vive.Compiler.Correspondence.Scheduling (phase)

variable {σ : Type} {p : Checked} {contracts : Contracts} {env : Handles} {R : Relation σ}
  {mail : σ → Mailbox} {plan : Blocking.Plan p name src contracts} {bond : σ → Credit} {driver : Hosted.Driver σ}

abbrev Shipments (plan : Blocking.Plan p name src contracts) (env : Handles) (mail : σ → Mailbox) (R : Relation σ)
    (bond : σ → Credit) (driver : Hosted.Driver σ) (cfg : Vive.Runtime.Service.RunOptions)
    (policy : RunPolicy) (allow : External.Admission) (mem : Reference.Memory) (host : σ) :=
  Contacts (Transmits plan.effects env mail R) (plan.worker.environment cfg policy allow bond) driver
    (boot plan.worker.root env.inputs mem).1 ((boot plan.worker.root env.inputs mem).2,host)

theorem simulates (need : Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : R host {}) (clear : ∀ k, mail host k = none)
    (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (prior : Shipments plan env mail R bond driver cfg policy allow mem host ticks) :
    Matched plan.effects env (Joined contracts env mail R) t after :=
  Blocking.Plan.simulates need ⟨begin,Held.empty _ clear⟩ ran (receiving prior)

theorem stored (need : Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : R host {}) (clear : ∀ k, mail host k = none)
    (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (prior : Shipments plan env mail R bond driver cfg policy allow mem host ticks) :
    Held contracts env (mail after) := by
  obtain ⟨_,_,_,_,_,held⟩ := simulates need begin clear ran prior
  exact held

theorem Shipment.arrival {name : Control.Name} {contracts : Contracts} {c : Effects.Provider}
    (shipped : Shipment d c args result from_ true after) (holds : Held contracts env from_)
    (rx : c.wait = .receive) (tag : contracts.carrier d c = some name) (dest : Control.payload d = some i) :
    ∃ k x, handle c args = some k ∧ from_ k = some ⟨c.payload d [],x⟩ ∧ result[i]! = some x ∧
      Control.Known env name (some x) := by
  cases shipped with
  | other skip => exact skip.elim (fun e => by cases dest.symm.trans e) (fun h => (h.2 rx).elim)
  | send role => cases rx.symm.trans role
  | receive _ target slot data got =>
    cases Option.some.inj (dest.symm.trans slot)
    exact ⟨_,_,target,got,data,holds _ _ got _ tag⟩

def endpoint (sites : List Nat) := Control.Name.one (.cons (.atom (.fresh sites)) .opaque)

def Envelope (env : Handles) (sites : List Nat) (x : Reference.Value) :=
  ∃ cap item, Control.bare x = .buffer cap #[item] ∧ Control.observed (some item) [0] = some (env.issued sites)

theorem envelope (known : Control.Known env (endpoint sites) (some x)) : Envelope env sites x := by
  cases known with
  | one body item =>
    exact ⟨_,_,Option.some.inj body,(item.field 0).handle (by simp [Control.Name.field,Control.Name.whole])⟩

theorem received (need : Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : R host {}) (clear : ∀ k, mail host k = none)
    (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (prior : Shipments plan env mail R bond driver cfg policy allow mem host ticks)
    {req : External.Request} {out : Reference.Effect} (send : Shipping contracts mail req after (some out) finish)
    (ok : out.ok) (effect : contracts req.declaration = some slotEffect) (rx : slotEffect.wait = .receive)
    (dest : Control.payload req.declaration = some i) (tag : contracts.carrier req.declaration slotEffect = some (endpoint sites)) :
    ∃ k value, handle slotEffect req.values = some k ∧ mail after k = some ⟨slotEffect.payload req.declaration [],value⟩ ∧
      out.slots[i]! = some value ∧ Envelope env sites value := by
  have transfer := send _ effect
  rw [ok] at transfer
  obtain ⟨_,_,target,post,landed,known⟩ := transfer.arrival (stored need begin clear ran prior) rx tag dest
  exact ⟨_,_,target,post,landed,envelope known⟩

end Delegation

end ViveProofs.Concurrency.Blocking
