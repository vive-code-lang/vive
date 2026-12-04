-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Costs

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Dynamic.Enumeration (scan Inventory Covers Stable Rows)
open Dynamic.History (pack packed marker sequence)

theorem Exact.limit {x : Store σ} {tag : Machine.Stop} (h : Exact e bits n tag x) : Deadline.Limit e bits n x.2.1 where
  lower := by
    rintro ts ⟨_,_,_,run,stopped⟩
    obtain ⟨_,done⟩ := finished_at run stopped
    exact ((h ts _ _).mp done).1
  reached := by
    intro ts le
    obtain ⟨_,_,_,go,_⟩ := h.ready le
    exact ⟨_,_,go,by cases tag <;> intro h <;> cases h⟩

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (separated : c.workers.Compatible xs poll)

variable {rows : Rows (Output σ)} {tries fuel : Nat} {h : σ} {m : Memory} {pol : RunPolicy}
variable (service : Supplies c.graph c.workers.names d poll)
  (r : (Invocation.mk (src.map meaning) name poll pol xs m h).collect tries fuel = some rows)
include c ok separated service r

theorem inventory : Deadline.Inventory (c.workers.session d cfg pol xs m h) (rows.map Prod.fst) where
  all := by
    intro pre loc
    obtain ⟨⟨_,out⟩,mem,rfl⟩ := List.mem_map.mp loc
    have choice := (Invocation.listed r).mp mem
    have done := (c.stored (r := marker) out).mp ((Invocation.response_iff _).mpr ⟨_,rfl,choice⟩)
    obtain ⟨_,k,_,time,_⟩ := (c.workers.exact_iff (cfg := cfg) ok service separated).mp done
    exact ⟨k,time.limit⟩
  covers := (c.timings (cfg := cfg) ok service r).covers

/-- A stock-order probe per complete grant list measures the
    unique worst-case deadline. Every worker timestamp list
    of that length suffices for every vote function. -/
theorem measure_iff :
    Deadline.measure (c.workers.session d cfg pol xs m h) (rows.map Prod.fst) ticks = some n ↔
      Deadline.Budget (c.workers.session d cfg pol xs m h) n ∧ n ≤ ticks.length :=
  Deadline.measure_iff (c.inventory ok separated service r)

omit r in
theorem budget_iff : (Invocation.mk (src.map meaning) name poll pol xs m h).Complete ↔
    aligned c.workers.proc xs ∧ ∃ n, Deadline.Budget (c.workers.session d cfg pol xs m h) n :=
  c.total_iff ok (c.workers.permutable separated) service

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
