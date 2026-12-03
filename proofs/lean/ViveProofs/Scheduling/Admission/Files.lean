-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Possibilities

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical (Packet resolveFiles resolveText)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals)
open Vive.Runtime.Service (RunOptions)
open Interleaving

/-- Outcomes of the parsed source under any first denied launch,
    including the case that every reached launch is admitted. -/
def SourceResult (source : Result α) (name : String) (policy : RunPolicy)
    (args : Actuals) (mem : Memory) (v : Option Packet) (final : Memory) :=
  ∃ front keys, source = .ok front ∧ observations front name = .ok keys ∧
    ∃ missed, Pattern keys missed ∧ Produced source name policy missed args mem v final

/-- All returns of the compiled entry, over arbitrary host
    decisions and choices of which worker to visit next. -/
def HostResult (compiled : Result Checked) (target : String) (policy : RunPolicy)
    (driver : Hosted.Driver σ) (cfg : RunOptions) (host : σ)
    (args : Actuals) (mem : Memory) (v : Option Packet) (final : Memory) :=
  ∃ input graph names q, compiled = .ok input ∧ input.prepareRoots target = .ok (graph,names) ∧
    graph.findProc? target = some q ∧ ∃ vote, Runs graph q policy driver cfg host vote args mem v final

theorem Catalog.results (c : Catalog src compiled root target nominal) (valid : c.assumptions xs mem) :
    SourceResult src root policy xs mem v final ↔ HostResult compiled target policy driver cfg host xs mem v final := by
  have selected := c.original.lexical.selected
  simp at selected
  simpa [SourceResult,HostResult,c.original.resolved,c.parsed,c.original.built,c.original.selected,selected,Executes] using
    c.outcomes_iff (value := v) (final := final) (policy := policy) (driver := driver) (cfg := cfg) (host := host) valid

theorem files_iff (c : Files files root target nominal) (valid : c.assumptions xs mem) :
    SourceResult (resolveFiles files) root policy xs mem v final ↔
      HostResult (Vive.Compiler.fromFiles files) target policy driver cfg host xs mem v final := c.results valid

theorem text_iff (c : Text text root target nominal) (valid : c.assumptions xs mem) :
    SourceResult (resolveText text) root policy xs mem v final ↔
      HostResult (Vive.Compiler.fromSource text) target policy driver cfg host xs mem v final := c.results valid

end ViveProofs.Scheduling.Admission
