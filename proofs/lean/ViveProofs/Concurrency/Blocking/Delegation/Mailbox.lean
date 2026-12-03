-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Supplement

/-! # Custody of a transmitted payload

    A successful send puts the actual buffer from the worker's
    argument into an empty mailbox at the submitted handle. The
    successful receive supplies that value to the output slot.
    The provider promises this transfer on its own invocations. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

namespace Delegation
open Effects.Control (Contracts Handles Thread)
open Reference.Interleaving

open Control (payload Known)

structure Packet where
  label : String
  value : Reference.Value

abbrev Mailbox := UInt64 → Option Packet

def store (mail : Mailbox) (key : UInt64) (msg : Option Packet) : Mailbox :=
  fun h => if h = key then msg else mail h

def handle (c : Effects.Provider) (args : Reference.Slots) := c.slot.bind fun j => Control.observed args[j]! []

inductive Shipment (d : Proc) (c : Effects.Provider) (args out : Reference.Slots) (mail : Mailbox) : Bool → Mailbox → Prop where
  | refused : Shipment d c args out mail false mail
  | other (skip : payload d = none ∨ (c.wait ≠ .send ∧ c.wait ≠ .receive)) : Shipment d c args out mail true mail
  | send (role : c.wait = .send) (target : handle c args = some key) (slot : payload d = some i)
      (data : args[i]! = some val) (space : mail key = none) :
      Shipment d c args out mail true (store mail key (some ⟨c.payload d [],val⟩))
  | receive (role : c.wait = .receive) (target : handle c args = some key) (slot : payload d = some i)
      (data : out[i]! = some val) (got : mail key = some ⟨c.payload d [],val⟩) :
      Shipment d c args out mail true (store mail key none)

def Shipping (contracts : Contracts) (mail : σ → Mailbox) : External.Rule σ :=
  fun r host val next => match val with
    | none => mail next = mail host
    | some out => ∀ c, contracts r.declaration = some c → Shipment r.declaration c r.values out.slots (mail host) out.ok (mail next)

def Held (contracts : Contracts) (env : Handles) (mail : Mailbox) :=
  ∀ key msg, mail key = some msg → ∀ name, contracts.named msg.label = some name → Known env name (some msg.value)

theorem Held.empty (mail : Mailbox) (clear : ∀ key, mail key = none) : Held contracts env mail := by
  intro key msg hit
  rw [clear] at hit
  contradiction

theorem Held.put (ok : Held contracts env mail)
    (given : ∀ name, contracts.named msg.label = some name → Known env name (some msg.value)) :
    Held contracts env (store mail key (some msg)) := by
  intro k m yes
  unfold store at yes
  split at yes
  · cases yes; exact given
  · exact ok k m yes

theorem Held.remove (ok : Held contracts env mail) : Held contracts env (store mail key none) := by
  intro k m yes
  unfold store at yes
  split at yes
  · contradiction
  · exact ok k m yes

end Delegation

end ViveProofs.Concurrency.Blocking
