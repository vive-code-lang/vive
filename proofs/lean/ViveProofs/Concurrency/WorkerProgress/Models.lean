-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.WorkerService
import ViveProofs.Concurrency.WorkerProgress.Clock
import ViveProofs.Concurrency.Blocking.Delegation
import ViveProofs.Concurrency.Locking.Cells

/-! # Provider assumptions of a worker service certificate

    The provider-free case uses the internal protocol network.
    A provider model names any supplemental calls and transmitted
    identities. The recursive lock model uses the shared bank.
    Each model only requires supplied calls on the current prefix
    and polls up to the first non-waiting turn. -/
namespace ViveProofs.Concurrency.WorkerProgress
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Effects.Control (Contracts Handles)

export Vive.Core.Reference.Interleaving.WorkerService (supplemental Payloads model)

abbrev Plan := WorkerService.Plan

abbrev Plan.worker (plan : Plan p name) : External.Plan p name := plan.entry

def Plan.provider (names : List String) (carry : Option Payloads) (c : Blocking.Plan p name (contracts := model names carry)) : Plan p name :=
  ⟨c.worker,.provider names carry c.effects⟩

def Plan.requires (plan : Plan p name) (bond : σ → External.Credit) (driver : Driver σ)
    (cfg : RunOptions) (policy : RunPolicy) (allow : External.Admission)
    (args : Slots) (mem : Memory) (host : σ) (ticks : List Nat) (t : Task) (w : World) (after : σ)
    (orders : List Nat → Prop) : Prop :=
  match plan.conditions with
  | .builtin .. => True
  | .provider names carry cert =>
    let c : Blocking.Plan p name (contracts := model names carry) := ⟨plan.worker,cert⟩
    ∃ (issued : List Nat → UInt64) (rel : Blocking.Relation σ),
      let env : Handles := ⟨args,issued⟩
      rel host {} ∧ c.models env rel bond driver cfg policy allow mem host ticks ∧
        ∀ order, orders order → Blocking.Polls (c.worker.environment cfg policy allow bond) driver env rel t w after order (model names carry)
  | .shared locks ports assets =>
    let c : Locking.Cells.Plan p name := ⟨⟨plan.worker,locks⟩,ports,assets⟩
    ∃ bank : σ → Provider.Shared.Bank, bond = Provider.Shared.bond bank ∧
      Locking.Cells.Clear (bank host) ∧ c.accepts bank driver cfg policy allow args mem host ticks ∧
        ∀ order, orders order → Locking.Cells.Polls (c.worker.environment cfg policy allow bond) driver bank t w after order

variable {σ : Type} {p : Checked} {bond : σ → External.Credit} {driver : Driver σ}

/-- For a carried endpoint, sending and receiving the same payload
    discharges the extra name in the model at each actual query. -/
theorem requires_of_transfers
    {c : Blocking.Plan p name (contracts := model names carry)} {env : Handles}
    (need : External.Needs c.worker.method p c.worker.root env.inputs mem (bond host))
    (begin : R host {}) (clear : ∀ k, mail host k = none)
    (ran : c.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (prior : Blocking.Delegation.Shipments c env mail R bond driver cfg policy allow mem host ticks)
    (poll : ∀ order, orders order → Blocking.Polls (c.worker.environment cfg policy allow bond) driver env R t w after order (model names carry)) :
    (Plan.provider names carry c).requires bond driver cfg policy allow env.inputs mem host ticks t w after orders :=
  ⟨env.issued,R,begin,Blocking.Delegation.models need begin clear ran prior,poll⟩

end ViveProofs.Concurrency.WorkerProgress
