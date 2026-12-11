-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import ViveProofs.Scheduling.Admission.Dynamic.External.Profile
import ViveProofs.Expressions.Progress.Inputs

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open ViveProofs.Concurrency
open Vive.Compiler.Correspondence
open Vive.Runtime.Service (RunOptions)
open Lexical (Packet resultWidth emitted)
open Lexical.Borrowed (Actuals aligned returned callArgs)
open Interleaving
variable {p : Checked} {d : Hosted.Driver σ}

namespace Workers
variable (c : Workers src p name target nominal)

theorem worker_eq : c.scope.proc = c.proc := Option.some.inj (c.scope.resolved.symm.trans c.selected)
abbrev names := c.scope.frame.names
abbrev args (xs : Actuals) := callArgs xs (resultWidth c.proc)
abbrev session (d : Hosted.Driver σ) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (m : Memory) (h : σ) :=
  Session.boot p cfg policy c.proc (c.args xs) m d h

theorem typed (inputs : aligned c.proc xs) : FrameOccupancy.Composition.Inputs p.records c.scope.proc.decl (c.args xs) := by
  have given : aligned c.lexical.entry.proc xs := by rw [c.toSequential.worker]; exact inputs
  have v := ViveProofs.Expressions.Progress.typed c.lexical given
  rw [c.worker_eq]
  rw [c.toSequential.worker] at v
  exact v

theorem visits (typed_ : aligned c.proc xs) (ans : Hosted.Respondent p c.names d)
    (reach : (c.session d cfg policy xs m h).Seen t s) :
    Hosted.Visits p.declarations p c.names policy c.scope.proc (c.args xs) t := by
  obtain ⟨_,_,run⟩ := reach
  unfold session at run
  rw [←c.worker_eq] at run
  exact (Hosted.prefixes (c := c.scope) (c.typed typed_) ans run).1.visits c.scope.control

theorem available (typed_ : aligned c.proc xs) (ans : Hosted.Respondent p c.names d) (yes : Runnable.Accepts p c.names d) :
    (c.session d cfg policy xs m h).ready (c.session d cfg policy xs m h).start (c.session d cfg policy xs m h).initial := by
  unfold session
  rw [←c.worker_eq]
  intro ts bits
  obtain ⟨t,w,k,run⟩ := Runnable.Throughout.run (policy := policy) (cfg := cfg) (driver := d) (admit := timed bits)
    (Runnable.ordinary c.scope c.runnable (c.typed typed_) ans yes) ts
  exact ⟨t,(w,k),run⟩

theorem safe (typed_ : aligned c.proc xs) (ans : Hosted.Respondent p c.names d)
    (reach : (c.session d cfg policy xs m h).Seen t s) :
    Interference.Clean (Confluence.job t) ∧ ∀ a ∈ Interference.leaves (Confluence.job t), Interference.supports a := by
  obtain ⟨clean,actives⟩ := Interference.known (c.visits typed_ ans reach)
  exact ⟨clean,fun _ mem => (actives _ mem).accepts c.validOps⟩

theorem model (ok : aligned c.proc xs) (service : Supplies p c.names d poll) (yes : Runnable.Accepts p c.names d) :
    Model (c.session d cfg policy xs m h) poll :=
  tracks service.linked (c.available ok service.replies yes) (fun reached => c.safe ok service.replies reached)

def Done (d : Hosted.Driver σ) (cfg : RunOptions) (pol : RunPolicy) (xs : Actuals)
    (x : Store σ) (v : Option Packet) (z : Store σ) (ticks : List Nat) :=
  ∃ slots, Finished (c.session d cfg pol xs x.1 x.2.2) x.2.1 ticks (.returned v.isSome slots) z ∧
    emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
