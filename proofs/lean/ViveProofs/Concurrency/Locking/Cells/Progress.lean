-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Cells.Schedule
import ViveProofs.Concurrency.Locking.Service

/-! # Progress with mutex contention

    The poll of a pending request supplies a response or waits
    on its requested cell. The inventory and clock then bound
    the number of waiting turns before a worker can execute. -/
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
open External (Session)
open Vive.Compiler.Correspondence.Scheduling (phase)
variable {σ : Type} {p : Checked} {c : Plan p name src} {driver : Driver σ} {bank : σ → Bank} {host : σ}

def Replies (p : Checked) (d : Driver σ) (bank : σ → Bank) (r : External.Request) (before : σ) :=
  ∃ val next, r.reply d before = .ok (val,next) ∧ Permission p bank r before val next ∧
    (val = none → WaitingOn r (bank before))

def Polls (e : Session σ) (d : Driver σ) (bank : σ → Bank) (t : Task) (w : World) (host : σ) (order : List Nat) :=
  ∀ {xs i ys before}, order = xs++i::ys → Blocking.Delayed e d t w host xs before →
    ∀ {r}, e.inspect i t w = .ok (t,w,some r) → Replies e.program d bank r before

theorem Plan.polls (needs : Needs c.worker.method p c.worker.root args mem (bond bank host))
    (ran : c.worker.history (bond bank) driver cfg policy allow args mem host ticks t w after)
    (poll : Polls (c.worker.environment cfg policy allow (bond bank)) driver bank t w after order) :
    Locking.Polls (c.worker.environment cfg policy allow (bond bank)) driver (fun h => count (bank h)) t w after order := by
  intro xs i ys before eq delay r ready
  obtain ⟨val,next,reply,permitted,wait⟩ := poll eq delay ready
  have ok := Plan.permits needs (ran.append delay.history) ready reply permitted
  refine ⟨val,next,reply,ok.1,?_⟩
  rintro rfl
  exact ⟨ok.2,(wait rfl).disabled⟩

theorem Plan.timely (needs : Needs c.worker.method p c.worker.root args mem (bond bank host))
    (clear : Clear (bank host))
    (run : c.run driver cfg policy allow args mem host ticks = .ok (t,w,after))
    (ok : c.accepts bank driver cfg policy allow args mem host ticks)
    (live_ : phase t = .live)
    (poll : Polls (c.worker.environment cfg policy allow (bond bank)) driver bank t w after (List.range' first (2^Interleaving.Waiting.depth t))) :
    Blocking.Timely (c.worker.environment cfg policy allow (bond bank)) driver t w after first := by
  have past := Plan.history needs run ok
  exact Locking.Plan.timely (count := (fun h => count (bank h))) needs (clear_iff.mp clear)
    past (Plan.moves needs past ok) live_ (Plan.polls needs past poll)

theorem Plan.recurrent (needs : Needs c.worker.method p c.worker.root args mem (bond bank host))
    (clear : Clear (bank host))
    (run : c.run driver cfg policy allow args mem host ticks = .ok (t,w,after))
    (ok : c.accepts bank driver cfg policy allow args mem host ticks)
    (live_ : phase t = .live) (fair : Interleaving.Waiting.Recurrent selector)
    (poll : ∀ n, Polls (c.worker.environment cfg policy allow (bond bank)) driver bank t w after (Fairness.interval selector first n)) :
    ∃ n, Blocking.Serves (c.worker.environment cfg policy allow (bond bank)) driver t w after (Fairness.interval selector first n) := by
  have past := Plan.history needs run ok
  exact Locking.Plan.recurrent (count := (fun h => count (bank h))) needs (clear_iff.mp clear)
    past (Plan.moves needs past ok) live_ fair (fun n => Plan.polls needs past (poll n))

end ViveProofs.Concurrency.Locking.Cells
