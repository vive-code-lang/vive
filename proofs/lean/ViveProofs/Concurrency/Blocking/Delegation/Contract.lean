-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Delegation.Transfer

/-! # From a raw FIFO shipment to the scheduler's interactions

    On a reached send, the state checker verifies the inferred
    payload against the sending slot. Keeping the actual value
    in the mailbox carries the identity to its receiving slot. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

namespace Delegation
open Effects.Control (Contracts Handles Thread)
open Reference.Interleaving

open External (describe)
variable {σ : Type} {p : Checked} {contracts : Contracts} {env : Handles} {R : Relation σ}
  {mail : σ → Mailbox} {cert : Control.Certificate p name contracts}

def Joined (contracts : Contracts) (env : Handles) (mail : σ → Mailbox) (R : Relation σ) : Relation σ :=
  fun host res => R host res ∧ Held contracts env (mail host)

abbrev Interacts (cert : Control.Certificate p name contracts) (env : Handles) (R : Relation σ)
    (who : Actor) (call : Hosted.Request p a) (before : σ) (answer : External.Answer) (after : σ) :=
  Consistent (fun t _ => Control.Issued env t) cert env R who call before answer after

def Transmits (cert : Control.Certificate p name contracts) (env : Handles) (mail : σ → Mailbox) (R : Relation σ) : Rule p σ :=
  fun actor _ req w host val after => Interacts cert env R actor req host val after ∧ Shipping contracts mail (describe req w) host val after

theorem ships {r : Hosted.Request p a} (ok : Transmits cert env mail R who r w host val after) :
    Agrees cert env (Joined contracts env mail R) who r host val after := by
  obtain ⟨control,transfer⟩ := ok
  intro state thread c reached pick taken contract linked
  obtain ⟨relation,stored⟩ := linked
  have next := control reached pick taken contract relation
  cases val with
  | none =>
    change mail after = mail host at transfer
    exact ⟨next,transfer.symm ▸ stored⟩
  | some out =>
    obtain ⟨resource,aligned,reserved,move⟩ := next
    have seen : p.procedure thread.active.name = .ok r.callee := taken.current.name ▸ callee r
    have input := Control.recognizes_entry reached pick seen (native r) contract taken.current.pc
    obtain ⟨carried,delivered⟩ := (transfer c contract).holds taken.current.slots input stored
    exact ⟨resource,⟨aligned,carried⟩,Control.Supplies.make reserved delivered,move⟩

theorem receiving (all : Contacts (Transmits cert env mail R) e driver t s ticks) :
    Models cert env (Joined contracts env mail R) e driver t s ticks := by
  intro before i rest u z eq path id a req val next sel loc got
  exact ships (all eq path req sel loc got)

end Delegation

end ViveProofs.Concurrency.Blocking
