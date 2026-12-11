-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import ViveProofs.Concurrency.Locking.Cells.Port
import ViveProofs.Concurrency.External.Receipt
import Vive.Core.Reference.Provider.Shared.Accounting

/-! # Contract of a shared-cell response

    The same posting transfers descriptor custody and changes the
    number of held cells. Only issued calls with well-typed arguments
    need a specified response. -/
namespace ViveProofs.Concurrency.Locking.Cells
open Vive.Core Reference
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Interleaving.Hosted (Driver)
open Provider.Shared (Cell Bank Posting Role Port)

open Provider.Shared (bond)
open FrameOccupancy.Composition (Inputs)
open External (Needs Answer describe)
open Interleaving.Runnable (boot)

structure Plan (p : Checked) (name : String) (src : Program := p.declarations)
    extends Locking.Plan p name src where
  ports : covered p
  assets : worker.method ≠ .regular → Provider.Shared.covered p

def Handoff (bank : σ → Bank) : External.Rule σ :=
  fun r host val next => match val with
  | none => bank next = bank host
  | some out => Provider.Shared.accepts r.declaration r.values out (bank host) (bank next)

def Permission (p : Checked) (bank : σ → Bank) : External.Rule σ :=
  fun r host val next => Inputs p.records r.declaration r.values → r.valid p val ∧ Handoff bank r host val next

variable {σ : Type} {p : Checked} {c : Plan p name src} {driver : Driver σ} {bank : σ → Bank} {host : σ}

theorem Plan.exchange (c : Plan p name src) (r : Interleaving.Hosted.Request p a)
    (got : (describe r w).reply driver host = .ok (val,next))
    (ok : Permission p bank (describe r w) host val next) :
    (c.worker.environment cfg policy allow (bond bank)).permits (describe r w) host val next ∧
      Locking.transfer (fun h => count (bank h)) (describe r w) host val next := by
  obtain ⟨valid,moved⟩ := ok r.typed
  cases val with
  | none =>
    change bank next = bank host at moved
    have same : count (bank next) = count (bank host) := congrArg count moved
    refine ⟨⟨valid,fun _ => ?_⟩,same⟩
    funext a
    unfold bond
    rw [moved]
  | some out =>
    have receipt : Interleaving.Hosted.Receipt driver r w.memory host out next := ⟨got,valid out rfl⟩
    exact ⟨⟨valid,fun h a => Provider.Shared.exchanged (c.assets h) receipt moved a⟩,
      transfer_delta (b := bank host) (c := bank next) (out := out) (port_valid c.ports r) moved⟩

theorem permission (law : Provider.Shared.Law p driver bank)
    (got : r.reply driver host = .ok (val,next)) (valid : External.Request.valid r p val) :
    Permission p bank r host val next := by
  intro typed
  refine ⟨valid,?_⟩
  cases val with
  | none => exact law.wait _ _ _ _ _ got
  | some out => exact law.transfer _ _ _ _ _ _ typed got

theorem Plan.permits (needs : Needs c.worker.method p c.worker.root args mem (bond bank host))
    (ran : c.worker.history (bond bank) driver cfg policy allow args mem host ticks t w after)
    (query : (c.worker.environment cfg policy allow (bond bank)).inspect i t w = .ok (t,w,some r))
    (got : r.reply driver after = .ok (val,next)) (ok : Permission p bank r after val next) :
    (c.worker.environment cfg policy allow (bond bank)).permits r after val next ∧
      Locking.transfer (fun h => count (bank h)) r after val next := by
  obtain ⟨_,_,_,⟨_,call,_,rfl,_⟩,_⟩ := External.Plan.pending needs ran query
  exact c.exchange call got ok

end ViveProofs.Concurrency.Locking.Cells
