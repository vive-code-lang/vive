-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Maximum
import ViveProofs.Scheduling.Admission.Dynamic.Enumeration.Results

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

variable (ok : c.assumptions xs m) (read : collect src name pol xs m fuel = some rows)
include c ok read

abbrev cases_ (rows : Rows Output) := rows.map Prod.fst

theorem fits : aligned c.proc xs := by
  obtain ⟨_,_,_,r⟩ := Enumeration.all read marker
  exact ((c.exact_iff (d := Hosted.closed) (cfg := {}) (h := ()) ok).mp r).1

theorem inventory : Inventory (c.engine d cfg pol host xs m) (cases_ rows) where
  all := by
    intro pre at_
    obtain ⟨⟨_,v,n⟩,mem,rfl⟩ := List.mem_map.mp at_
    have produce := History.supplies_iff.mp ((Enumeration.listed read).mp mem)
    obtain ⟨fit,k,slots,time,_⟩ := (c.exact_iff (d := d) (cfg := cfg) (h := host) ok).mp produce
    exact ⟨k,of_exact (c.workers.model fit) time⟩
  covers := by
    intro bits
    obtain ⟨pre,rest,eq,output,mem⟩ := Enumeration.compact.mp (Enumeration.checked read).cover bits
    exact ⟨pre,List.mem_map.mpr ⟨_,mem,rfl⟩,rest,eq⟩

omit read in
/-- A successful lexical search is equivalent to a unique
    worst-case turn threshold on the actual hosted graph. -/
theorem complete_iff : Enumeration.Complete src name pol xs m ↔
    aligned c.proc xs ∧ ∃ n, Budget (c.engine d cfg pol host xs m) n := by
  constructor
  · rintro ⟨_,_,read⟩
    have ok_ := inventory (d := d) (cfg := cfg) (host := host) c ok read
    obtain ⟨k,cap⟩ := ok_.exists_
    have fit := fits c ok read
    exact ⟨fit,k,sharp ok_.covers cap⟩
  · rintro ⟨fit,n,bound⟩
    apply Enumeration.complete_iff.mpr
    intro b
    have all := bound.sufficient (List.range n) (by simp)
    obtain ⟨_,_,_,run,no⟩ := required (available bound.sufficient) List.nodup_range all b
    obtain ⟨_,done⟩ := (c.workers.model fit).stopped run no
    obtain ⟨v,_,src_,_⟩ := c.completed fit ok done
    exact ⟨v,_,_,src_⟩

end ViveProofs.Scheduling.Admission.Dynamic.Deadline
