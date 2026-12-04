-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Enumeration
import ViveProofs.Scheduling.Admission.Dynamic.External.Ballots.Times

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Dynamic.History (pack marker)
open Dynamic.Enumeration (Rows)
open Deadline (Budget)
open Vive.Compiler.Correspondence.Scheduling (phase)

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (law : c.workers.Permutable xs poll)
  (service : Supplies c.graph c.workers.names d poll)
include c ok law service

variable {rows : Rows (Output σ)} {tries fuel : Nat} {h : σ} {m : Memory} {pol : RunPolicy}
variable (table : (Invocation.mk (src.map meaning) name poll pol xs m h).collect tries fuel = some rows)
include table

omit law ok service in
theorem fitted : aligned c.workers.proc xs := by
  obtain ⟨_,_,answer⟩ := Invocation.total table marker
  exact shaped c.workers.toSequential ((c.stored _).mp answer)

omit law in
theorem timings : Ballots.Times (c.workers.session d cfg pol xs m h) (rows.map Prod.fst) where
  all := by
    intro pre loc
    obtain ⟨⟨_,out⟩,mem,rfl⟩ := List.mem_map.mp loc
    have choice := (Invocation.listed table).mp mem
    have done := (c.stored (r := marker) out).mp ((Invocation.response_iff _).mpr ⟨_,rfl,choice⟩)
    obtain ⟨_,k,_,⟨_,_,_,path_,_⟩,_⟩ := (c.workers.left_iff (cfg := cfg) ok service).mp done
    exact Deadline.serial path_ (by intro h; cases h)
  covers := by
    intro b
    obtain ⟨pre,rest,eq,out,mem⟩ := Enumeration.compact.mp (Invocation.checked table).cover b
    exact ⟨pre,List.mem_map.mpr ⟨_,mem,rfl⟩,rest,eq⟩

theorem balanced : Ballots.Balanced (c.workers.session d cfg pol xs m h) :=
  Ballots.balanced c.workers (c.fitted table) service law (Ballots.total (c.timings ok service table))

/-- Probe the left-priority order once for each source grant
    prefix. The largest count is the least number of turns
    sufficient for all voters and every worker order, even
    when both children can request further grants. -/
theorem measure_left_iff :
    Deadline.measure (c.workers.session d cfg pol xs m h) (rows.map Prod.fst) (List.replicate ticks 0) = some n ↔
      Budget (c.workers.session d cfg pol xs m h) n ∧ n ≤ ticks :=
  Ballots.measure_iff (c.balanced ok law service table) (c.timings ok service table)

omit table law in
theorem completed (fit : aligned c.workers.proc xs) (budget : Budget (c.workers.session d cfg pol xs m h) n) :
    (Invocation.mk (src.map meaning) name poll pol xs m h).Complete := by
  apply Invocation.complete_iff.mpr
  intro b
  obtain ⟨t,s,r,run⟩ := (Deadline.available budget.sufficient).script (List.replicate n 0) b
  obtain ⟨_,done⟩ := finished_at (e := c.workers.session d cfg pol xs m h) run (Ballots.ends budget run (by simp))
  obtain ⟨v,val⟩ := c.workers.left_terminal (x := (m,b,h)) ok service fit done
  exact ⟨r,(v,s.1.memory,s.2),(c.stored _).mpr val⟩

omit table in
/-- Exhaustive termination of the lexical reader is equivalent
    to a finite uniform deadline for the actual hosted worker. -/
theorem total_iff : (Invocation.mk (src.map meaning) name poll pol xs m h).Complete ↔
    aligned c.workers.proc xs ∧ ∃ n, Budget (c.workers.session d cfg pol xs m h) n := by
  constructor
  · rintro ⟨_,_,_,r⟩
    have known := c.timings (cfg := cfg) ok service r
    obtain ⟨n,max_⟩ := known.exists_
    exact ⟨c.fitted r,n,Ballots.sharp (c.balanced ok law service r) known.covers max_⟩
  · rintro ⟨fit,_,limit⟩
    exact c.completed ok service fit limit

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
