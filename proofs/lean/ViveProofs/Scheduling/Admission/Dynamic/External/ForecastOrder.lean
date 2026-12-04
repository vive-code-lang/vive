-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Receipt
import ViveProofs.Scheduling.Admission.Dynamic.External.Every

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
variable {trial : Poller τ} {real : Poller σ} {tested : Hosted.Driver τ} {d : Hosted.Driver σ} {project_ : τ → σ}
  {reason : τ → Option String}
open Scheduler (World Task Activation)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy}


def possibilities (rows : Enumeration.Rows (Output τ)) (project_ : τ → σ) (reason : τ → Option String) :=
  (rows.map Prod.snd).map (consequence project_ reason)

namespace Translation
variable {α : Type} {src : Result α} {meaning : α → Lexical.Borrowed.Program} {compiled : Result Checked}
  (c : Translation meaning src compiled name target nominal) (ok : c.workers.valid xs)
  (law : Comparison c.graph c.workers.names project_ reason tested d trial real)
  (sync : c.workers.Permutable xs trial)
include c ok law sync
variable {rows : Enumeration.Rows (Output τ)} {tries fuel : Nat} {h : τ} {m : Memory} {pol : RunPolicy} {ts : List Nat}
variable (table : (Invocation.mk (src.map meaning) name trial pol xs m h).collect tries fuel = some rows)
  (clean : reason h = none)
include table clean


variable (budget : Deadline.Budget (c.workers.session tested cfg pol xs m h) n) (le : n ≤ ts.length)
include budget le

/-- Each particular schedule and voter receives the
    forecast of its own trial outcome by the deadline. -/
theorem forecast_vote (vote : Nat → Activation → Bool) :
    ∃ out ∈ rows.map Prod.snd, c.workers.ResultAt tested cfg pol xs m h out.1 out.2.1 out.2.2 ts vote ∧
      Received c.graph c.workers.proc d cfg pol xs m (project_ h) ts vote (consequence project_ reason out) := by
  obtain ⟨out,mem,hit⟩ := c.every ok sync law.offered table budget le vote
  exact ⟨out,mem,hit,law.test.received clean hit⟩

/-- After the trial deadline, every order with fresh
    timestamps realizes exactly the listed outcomes.
    The actual provider may fail in a concurrent worker. -/
theorem forecast_order (fresh : ts.Nodup) :
    out ∈ possibilities rows project_ reason ↔
      ∃ vote, Received c.graph c.workers.proc d cfg pol xs m (project_ h) ts vote out := by
  constructor
  · intro member
    obtain ⟨⟨v,n,k⟩,mem,rfl⟩ := List.mem_map.mp member
    obtain ⟨vote,go⟩ := c.full_order ok sync law.offered table budget le mem fresh
    exact ⟨vote,law.test.received clean go⟩
  · rintro ⟨vote,got⟩
    obtain ⟨x,mem,_,answer⟩ := c.forecast_vote ok law sync table clean budget le vote
    exact List.mem_map.mpr ⟨x,mem,answer.unique got⟩

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
