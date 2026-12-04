-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Measure
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Available

namespace ViveProofs.Scheduling.Admission.Dynamic.Deadline
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Dynamic.History (pack marker)
variable {e : Session σ}


abbrev Span (e : Session σ) (pre : List Bool) (n : Nat) := Limit e (pack pre marker) n marker

theorem Span.works (run : Span e pre k) (tail : Bits) (le : k ≤ ticks.length) :
    Returns e (pack pre tail) ticks := by
  obtain ⟨t,s,go,no⟩ := run.reached le
  obtain ⟨choices,same,replay⟩ := reusable go
  cases History.packed same
  exact ⟨t,s,tail,replay tail,no⟩

theorem span_iff (known : ∃ n, Span e pre n) :
    clock e (pack pre marker) ticks = some k ↔ Span e pre k ∧ k ≤ ticks.length := by
  constructor
  · intro read
    obtain ⟨n,exact_⟩ := known
    obtain ⟨rfl,len⟩ := (measured exact_).mp read
    exact ⟨exact_,len⟩
  · rintro ⟨time,len⟩
    exact (measured time).mpr ⟨rfl,len⟩

end ViveProofs.Scheduling.Admission.Dynamic.Deadline
