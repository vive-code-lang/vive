-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Workers

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open ViveProofs.Concurrency
open Vive.Compiler.Correspondence
open Vive.Runtime.Service (RunOptions)
open Lexical (Packet resultWidth emitted)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Scheduler (Activation)
variable {p : Checked} {d : Hosted.Driver σ} {poll : Poller σ}

def ResultAt (p : Checked) (q : CheckedProc) (d : Hosted.Driver σ) (cfg : RunOptions) (pol : RunPolicy) (xs : Actuals)
    (m : Memory) (h : σ) (out : Option Packet) (n : Memory) (k : σ)
    (ticks : List Nat) (vote : Nat → Activation → Bool) :=
  aligned q xs ∧ ∃ slots hs bs w,
    (Session.boot p cfg pol q (Lexical.Borrowed.callArgs xs (resultWidth q)) m d h).run ticks vote = .ok (.returned (.returned out.isSome slots) hs bs,w,k) ∧
    w.memory = n ∧ emitted xs.length (resultWidth q) out slots ∧ returned xs slots

namespace Workers
variable (c : Workers src p name target nominal)

abbrev ResultAt := @External.ResultAt σ p c.proc

variable (ok : c.valid xs) (service : Supplies p c.names d poll) (yes : Runnable.Accepts p c.names d)
include c ok service yes

/-- Source execution with eventual native replies on the left,
    actual split workers with per-attempt polling on the right.
    The reference visits the left child first at each fork. -/
theorem left_iff {x z : Store σ} :
    (source src pol (settled poll)).produces name xs x v z ↔
      aligned c.proc xs ∧ ∃ n, c.Done d cfg pol xs x v z (List.replicate n 0) := by
  rw [ordered_result c.toSequential ok service.words c.replayable c.local_]
  constructor
  · rintro ⟨input,slots,n,run,answer⟩
    have act : Model (c.session d cfg pol xs x.1 x.2.2) poll := c.model input service yes
    exact ⟨input,n,slots,complete act run,answer⟩
  · rintro ⟨input,_,slots,path,answer⟩
    obtain ⟨i,_,run⟩ := finished (c.model input service yes) path
    exact ⟨input,slots,i,run,answer⟩

/-- Some timestamped schedule and voter realize every lexical
    outcome, preserving the complete updated supplier state. -/
theorem realized {x z : Store σ} (value : (source src pol (settled poll)).produces name xs x v z) :
    ∃ ticks vote, c.ResultAt d cfg pol xs x.1 x.2.2 v z.1 z.2.2 ticks vote := by
  obtain ⟨fit,_,slots,⟨hs,bs,w,run,mem⟩,answer⟩ := (c.left_iff (cfg := cfg) ok service yes).mp value
  obtain ⟨ticks,vote,_,actual⟩ := run.reproducible
  exact ⟨ticks,timed vote,fit,slots,hs,bs,w,actual,mem,answer⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
