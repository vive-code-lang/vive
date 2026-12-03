-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.Replay

/-! # Typed frames and events on the actual provider trace

    Each internal activation has the compiler's incoming row for
    its instruction. A return has the declared output frame. A
    terminal root fault releases the enumerated active and saved
    frames. Provider premises refer to this trace alone. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Runnable (boot)
open Hosted (Visits Trace Terminal)

variable {σ : Type} {driver : Driver σ} {bond : σ → Credit} {host : σ}

abbrev Plan.history (c : Plan p name src) (bond : σ → Credit) (driver : Driver σ)
    (cfg : RunOptions) (policy : RunPolicy) (allow : Admission) (args : Slots) (mem : Memory) (host : σ)
    (ticks : List Nat) (u : Task) (v : World) (after : σ) :=
  History (c.environment cfg policy allow bond) driver (boot c.root args mem).1 ((boot c.root args mem).2,host) ticks u (v,after)

def Plan.audit (c : Plan p name src) (driver : Driver σ) (cfg : RunOptions) (policy : RunPolicy)
    (args : Slots) (mem : Memory) (host : σ) (u : Task) (v : World) (after : σ) :=
  let (t,w) := boot c.root args mem
  (Visits src p c.names policy c.root args u ∧ Trace driver p cfg policy t w host u v after) ∨
  ∃ a before, Visits src p c.names policy c.root args (.active a) ∧
    Trace driver p cfg policy t w host (.active a) before after ∧ Terminal p policy a before u v

def Plan.unwinds (c : Plan p name src) := decide (c.method = Method.regular)

theorem Plan.control (c : Plan p name src) : Hosted.Control p c.names c.unwinds := by
  obtain ⟨_,_,_,_,family⟩ := c
  cases family with
  | ordinary scope _ => exact scope.control
  | linear _ law _ => exact law.control
  | reserved _ law _ => exact law.control

theorem Plan.record (c : Plan p name src)
    (needs : Needs c.method p c.root args mem (bond host))
    (h : c.history bond driver cfg policy allow args mem host ticks u v after) :
    c.audit driver cfg policy args mem host u v after := by
  have ran := h.restricted (c.starts bond host args mem needs cfg policy allow)
  have answers : Hosted.Respondent p c.names (restricted (c.environment cfg policy allow bond).permits driver) :=
    restricted_respondent
  obtain ⟨_,_,_,_,family⟩ := c
  cases family with
  | ordinary scope _ =>
    have steps := scope.prefixes (w := (boot scope.proc args mem).2) needs.1 answers ran
    rcases steps.outcome with ⟨live,trace⟩ | ⟨a,before,trace,live,stop⟩
    · exact .inl ⟨live.visits scope.control,trace_actual trace⟩
    · exact .inr ⟨a,before,live.visits scope.control,trace_actual trace,stop⟩
  | linear scope law _ =>
    obtain ⟨live,trace,_⟩ := law.parallel (w := (boot scope.root args mem).2) needs.1 needs.2.1 answers
      (restricted_accounted (method := .linear) (by decide)) needs.2.2 ran
    exact .inl ⟨live.visits law.control,trace_actual trace⟩
  | reserved scope law _ =>
    obtain ⟨typed,_,available,store,funds⟩ := needs
    obtain ⟨_,_,_,live,trace,_⟩ := law.authorized (w := (boot scope.root args mem).2) typed available.initial store
      answers (restricted_accounted (method := .reserved) (by decide)) funds ran
    exact .inl ⟨live.forest.visits law.control,trace_actual trace⟩

theorem Plan.returns {c : Plan p name src} (needs : Needs c.method p c.root args mem (bond host))
    (h : c.history bond driver cfg policy allow args mem host ticks (.returned (.returned tag slots) held banks) v after) :
    Hosted.Returned p policy c.root args slots tag ∧ FrameOccupancy.Composition.Outputs p.records c.root.decl args tag slots := by
  rcases c.record needs h with ⟨live,_⟩ | ⟨_,_,_,_,stop⟩
  · cases live with | done _ ret out => exact ⟨ret,out⟩
  · cases stop

theorem Plan.faults {c : Plan p name src} (needs : Needs c.method p c.root args mem (bond host))
    (h : c.history bond driver cfg policy allow args mem host ticks (.returned (.fault msg) held banks) v after) :
    ∃ a before, Visits src p c.names policy c.root args (.active a) ∧
      Trace driver p cfg policy (boot c.root args mem).1 (boot c.root args mem).2 host (.active a) before after ∧
      Terminal p policy a before (.returned (.fault msg) held banks) v := by
  rcases c.record needs h with ⟨live,_⟩ | drained
  · cases live
  · exact drained

end ViveProofs.Concurrency.External
