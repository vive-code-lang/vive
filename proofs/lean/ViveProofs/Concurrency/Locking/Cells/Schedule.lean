-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Cells.Contract

/-! # Held count throughout an actual worker schedule

    Every live holder contributes one to the total in the bank.
    Returns release all held cells, including after a fallible
    operation. -/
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
variable {σ : Type} {p : Checked} {c : Plan p name src} {driver : Driver σ} {bank : σ → Bank} {host : σ}

abbrev Plan.run (c : Plan p name src) (driver : Driver σ)
    (cfg : RunOptions) (policy : RunPolicy) (allow : External.Admission) (args : Slots) (mem : Memory) (host : σ) (ticks : List Nat) :=
  Interleaving.Hosted.run driver p cfg policy (boot c.worker.root args mem).1 ((boot c.worker.root args mem).2,host) ticks allow

abbrev Plan.accepts (c : Plan p name src) (bank : σ → Bank) (driver : Driver σ)
    (cfg : RunOptions) (policy : RunPolicy) (allow : External.Admission) (args : Slots) (mem : Memory) (host : σ) :=
  External.Allows (c.worker.environment cfg policy allow (bond bank)) driver (Permission p bank) (boot c.worker.root args mem).1 ((boot c.worker.root args mem).2,host)

theorem Plan.history (needs : Needs c.worker.method p c.worker.root args mem (bond bank host))
    (run : c.run driver cfg policy allow args mem host ticks = .ok (t,w,after))
    (ok : c.accepts bank driver cfg policy allow args mem host ticks) :
    c.worker.history (bond bank) driver cfg policy allow args mem host ticks t w after := by
  have first := c.worker.starts (bond bank) host args mem needs cfg policy allow
  rcases first.outcome ticks (driver := driver) with ⟨_,_,trace⟩ | ⟨_,fail⟩ | broken
  · cases trace.run.symm.trans run
    exact trace
  · cases (External.Failed.reports fail).symm.trans run
  · obtain ⟨_,_,_,_,⟨v,h⟩,_,eq,prev,site,_,_,reply,bad⟩ := broken
    exact (bad (Plan.permits needs prev site reply (ok eq prev.run site _ _ reply)).1).elim

theorem Plan.moves (needs : Needs c.worker.method p c.worker.root args mem (bond bank host))
    (ran : c.worker.history (bond bank) driver cfg policy allow args mem host ticks t w after)
    (ok : c.accepts bank driver cfg policy allow args mem host ticks) :
    c.toPlan.transfers (fun h => count (bank h)) (bond bank) driver cfg policy allow args mem host ticks := by
  intro xs i ys u z r eq prev seen val next reply
  have auth := ok eq prev seen _ _ reply
  subst ticks
  obtain ⟨_,_,h,_⟩ := ran.take
  cases prev.symm.trans h.run
  exact (Plan.permits needs h seen reply auth).2

theorem Plan.accounts (needs : Needs c.worker.method p c.worker.root args mem (bond bank host))
    (clear : Clear (bank host))
    (run : c.run driver cfg policy allow args mem host ticks = .ok (t,w,after))
    (ok : c.accepts bank driver cfg policy allow args mem host ticks) :
    Locking.Inventory c.locks.facts t (count (bank after)) := by
  have h := Plan.history needs run ok
  exact Locking.Plan.account (count := (fun h => count (bank h))) needs (clear_iff.mp clear) h (Plan.moves needs h ok)

theorem Plan.released (needs : Needs c.worker.method p c.worker.root args mem (bond bank host))
    (clear : Clear (bank host))
    (run : c.run driver cfg policy allow args mem host ticks = .ok (.returned stop tokens boxes,w,after))
    (ok : c.accepts bank driver cfg policy allow args mem host ticks) :
    Clear (bank after) :=
  clear_iff.mpr (Plan.accounts needs clear run ok).zero

end ViveProofs.Concurrency.Locking.Cells
