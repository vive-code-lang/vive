-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Results
import ViveProofs.Scheduling.Admission.Dynamic.External.SourceRun

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Vive.Runtime.Service (RunOptions)
open Lexical (Packet)
open Lexical.Borrowed (Actuals)
open Interleaving

/-- Independent, executable source observations over all
    launch sequences and all terminating provider probes. -/
def Yields (src : Result Lexical.Borrowed.Program) (name : String) (poll : Poller σ) (pol : RunPolicy)
    (xs : Actuals) (m : Memory) (h : σ) (v : Option Packet) (n : Memory) (k : σ) :=
  ∃ bits rest fuel tries log, interpret src pol poll fuel tries name xs (m,bits,h) = some (log,v,n,rest,k)

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (separated : c.workers.Permutable xs poll)
include c ok separated

/-- All observed outcomes in the physical selected graph agree
    with the request-aware lexical reader of the original source. -/
theorem responses (service : Supplies c.graph c.workers.names d poll) :
    Yields (src.map meaning) name poll pol xs m h v n k ↔ Occurs compiled target d cfg pol xs m h v n k := by
  rw [c.occurs,←c.workers.responses ok service separated]
  exact exists_congr (fun _ => exists_congr (fun _ => c.reads))

/-- For each possible result, the threshold is independent
    of order. Each fresh timestamp can carry its own vote. -/
theorem threshold (service : Supplies c.graph c.workers.names d poll) :
    Yields (src.map meaning) name poll pol xs m h v n k ↔
      ∃ cost, Threshold (fun ts => ∃ vote, c.workers.ResultAt d cfg pol xs m h v n k ts vote) cost := by
  rw [c.responses (cfg := cfg) ok separated service,c.occurs]
  apply threshold_iff
  rintro ts ys ⟨_,reached⟩ fresh le
  obtain ⟨_,new_⟩ := c.workers.voted_order service separated reached fresh le
  exact ⟨_,new_⟩

omit separated in
theorem results (separated : c.workers.Compatible xs poll) (service : Supplies c.graph c.workers.names d poll) :
    Yields (src.map meaning) name poll pol xs m h v n k ↔ Occurs compiled target d cfg pol xs m h v n k :=
  c.responses ok (c.workers.permutable separated) service

omit separated in
theorem word_results (apart : c.workers.Separated xs) (coverage : WordService.covers layouts c.graph) (gen : WordService.Generator σ) :
    Yields (src.map meaning) name (WordService.build layouts gen) pol xs m h v n k ↔
      Occurs compiled target (driver (WordService.build layouts gen)) cfg pol xs m h v n k :=
  c.results ok (c.workers.compatible (c.workers.outer apart)) (WordService.realizes coverage gen)

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
