-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Maximum

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open History (marker)
variable {F : Family α} [Inhabited α] {g : Poller σ}

open Enumeration (Rows)
variable {β : Type} {src : Result β} {meaning : β → Lexical.Borrowed.Program} {compiled : Result Checked}
  (c : Translation meaning src compiled name target nominal) (ok : c.workers.valid xs)
  (valid_ : Valid F c.graph c.workers.names) (plan : c.workers.Protected xs)
  {batch : Cases α} {letters : List α} (all : ∀ a : α, a ∈ letters)
  (run : explore F (src.map meaning) name pol xs m letters depth tries fuel = some batch)

open History (pack)
open ViveProofs.Concurrency

def clock (r : Interference.Source) (F : Family α) (k : Nat) (x : Candidate α) :=
  Deadline.clock (system r (strict F) x.1) (pack x.2 marker) (List.replicate k 0)

def measure (r : Interference.Source) (F : Family α) (batch : Cases α) (k : Nat) :=
  latest ((scenarios batch).map (clock r F k))

include c ok valid_ plan all run

/-- The maximum left-priority cost of the exhaustive lexical
    cases is the least uniform deadline over all admissible
    suppliers and all worker decisions. -/
theorem measure_iff :
    measure (origin c.workers cfg pol xs m) F batch ticks = some n ↔ Budget (origin c.workers cfg pol xs m) F n ∧ n ≤ ticks := by
  let r := origin c.workers cfg pol xs m
  have data := complete c ok valid_ all run cfg
  have fit := fits c all run
  have reading_ : measure r F batch ticks = some n ↔ Maximum r F batch n ∧ n ≤ ticks :=
    limit_iff (time := Time r F) (fun x mem _ => Deadline.serial_iff (data.reads x mem))
  rw [reading_]
  constructor
  · rintro ⟨high,le⟩; exact ⟨sharp c.workers fit valid_ plan data high,le⟩
  · rintro ⟨bound,le⟩
    obtain ⟨_,high⟩ := data.maximum
    exact ⟨(Admission.Threshold.unique (sharp c.workers fit valid_ plan data high) bound) ▸ high,le⟩

theorem bounded : ∃ n, Budget (origin c.workers cfg pol xs m) F n := by
  have data := complete c ok valid_ all run cfg
  obtain ⟨_,hi⟩ := data.maximum
  exact ⟨_,sharp c.workers (fits c all run) valid_ plan data hi⟩

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
