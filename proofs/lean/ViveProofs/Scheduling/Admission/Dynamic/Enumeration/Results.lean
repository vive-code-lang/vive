-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Enumeration.Complete

namespace ViveProofs.Scheduling.Admission.Dynamic.Enumeration
open Vive.Core Reference

open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet resolveFiles resolveText emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open ViveProofs.Expressions
open Interleaving
variable {α : Type} [Origin α] {src : Result α} {d : Hosted.Driver σ}
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program)
open Dynamic.History (Supplied pack votes)

open Dynamic.History (Observed)

def values (rows : Rows Output) := (rows.map Prod.snd).map Prod.fst

variable (c : Certificate src compiled name target nominal) (ok : c.assumptions xs m)
variable (run : collect src name pol xs m fuel = some rows)
include c ok run

/-- Each source row corresponds to a hosted return with exactly
    that chronological bit list, output packet and storage. -/
theorem histories : (bits,v,n) ∈ rows ↔
    aligned c.proc xs ∧ ∃ ticks slots, Observed (c.engine d cfg pol h xs m) ticks bits (.returned v.isSome slots) n ∧
      emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots :=
  (listed run).trans (History.reports_iff c ok)

theorem results : (v,n) ∈ rows.map Prod.snd ↔ HostResult compiled target pol d cfg h xs m v n :=
  (outcomes run).trans (c.results ok)

theorem packets : v ∈ values rows ↔ ∃ n, HostResult compiled target pol d cfg h xs m v n := by
  constructor
  · intro present
    obtain ⟨⟨_,_⟩,found,rfl⟩ := List.mem_map.mp present
    exact ⟨_,(results c ok run).mp found⟩
  · rintro ⟨n,raw⟩
    exact List.mem_map.mpr ⟨(v,n),(results c ok run).mpr raw,rfl⟩

end ViveProofs.Scheduling.Admission.Dynamic.Enumeration
