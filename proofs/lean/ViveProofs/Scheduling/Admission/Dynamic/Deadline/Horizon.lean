-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Source

namespace ViveProofs.Scheduling.Admission.Dynamic.Deadline
open Vive.Core Reference

open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet resolveFiles resolveText emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open ViveProofs.Expressions
open Interleaving
variable {α : Type} [Origin α] {src : Result α} {d : Hosted.Driver σ}
open Dynamic.History (pack marker)
open Dynamic.Enumeration (collect Rows Output)
variable (c : Certificate src compiled name target nominal)


/-- Evaluate the source decision tree, then measure the real
    scheduler once per distinct complete list of proposals. -/
def horizon (d : Hosted.Driver σ) (cfg : RunOptions) (policy : RunPolicy) (h : σ) (xs : Actuals)
    (mem : Memory) (fuel : Nat) (probe : List Nat) := do
  let rows ← collect src name policy xs mem fuel
  measure (c.engine d cfg policy h xs mem) (cases_ rows) probe

variable (ok : c.assumptions xs m)
include ok

theorem table_iff (r : collect src name pol xs m fuel = some rows) :
    measure (c.engine d cfg pol h xs m) (cases_ rows) ticks = some n ↔ Budget (c.engine d cfg pol h xs m) n ∧ n ≤ ticks.length :=
  measure_iff (c.workers.stable (fits c ok r) ok.2 c.one) (inventory c ok r)

theorem horizon_iff :
    horizon c d cfg pol h xs m fuel ticks = some n ↔
      (collect src name pol xs m fuel).isSome ∧ Budget (c.engine d cfg pol h xs m) n ∧ n ≤ ticks.length := by
  unfold horizon
  cases r : collect src name pol xs m fuel
  · simp
  · simp only [bind,Option.bind,Option.isSome_some,true_and]
    exact table_iff c ok r

theorem measured_iff :
    (∃ fuel, horizon c d cfg pol h xs m fuel ticks = some n) ↔
      aligned c.proc xs ∧ Budget (c.engine d cfg pol h xs m) n ∧ n ≤ ticks.length := by
  constructor
  · rintro ⟨k,r⟩
    obtain ⟨hit,max_,len⟩ := (horizon_iff c ok).mp r
    obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨fits c ok read,max_,len⟩
  · rintro ⟨fit,cap,le⟩
    obtain ⟨n,_,run⟩ := (complete_iff c ok).mpr ⟨fit,_,cap⟩
    exact ⟨n,(horizon_iff c ok).mpr ⟨by simp [run],cap,le⟩⟩

end ViveProofs.Scheduling.Admission.Dynamic.Deadline
