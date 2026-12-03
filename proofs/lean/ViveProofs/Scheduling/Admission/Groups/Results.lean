-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Groups.Catalog
import ViveProofs.Scheduling.Admission.Files
import ViveProofs.Scheduling.Admission.Progress

namespace ViveProofs.Scheduling.Admission.Groups
open Vive.Core Reference

open Interleaving
open Vive.Compiler.Correspondence.Tasks.History (hosted_log Recorded)
open Vive.Compiler.Correspondence.Scheduling (driven)
open Vive.Compiler.Correspondence.Lexical (Packet Denials emitted)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)

variable {α : Type} [Origin α] {src : Result α}

/-- Each named scope may have any subset of its jobs declined.
    The source reads its own lexical binders before evaluating
    the parent with these decisions. -/
def Produces (src : Result α) (name : String) (parents : List String) (policy : RunPolicy) (xs : Actuals)
    (mem : Memory) (v : Option Packet) (final : Memory) :=
  ∃ f names, src = .ok f ∧ listed f parents = .ok names ∧
    ∃ ds : Denials, ds.Sublist names ∧ Produced src name policy ds xs mem v final

namespace Catalog
variable (c : Catalog src compiled root target nominal selection) {driver : Hosted.Driver σ}

abbrev start := boot c.original

theorem closed : Closed c.original.graph := by
  let inst := c.cases [] ((sublist c.jobs).mpr (List.nil_sublist _))
  exact Mask.closed _ inst.parallel.closed

theorem ready (fit : aligned c.worker xs) :
    ∃ t w, Hosted.run driver c.original.graph cfg policy (c.start xs mem).1 ((c.start xs mem).2,host) ticks vote = .ok (t,w) := by
  let cert := c.cases [] ((sublist c.jobs).mpr (List.nil_sublist _))
  obtain ⟨t,w,h,run⟩ := Runnable.Throughout.run (Instance.live (c := c.original) (driver := driver) (cfg := cfg) (policy := policy)
    (mem := mem) (host := host) (vote := vote) cert fit) ticks
  exact ⟨t,(w,h),run⟩

theorem matched (run : Recorded (driven driver c.original.graph cfg policy vote) Prod.fst
      (c.start xs mem).1 ((c.start xs mem).2,host) ticks log out last) :
    (mask (chosen c.jobs log)).agrees policy log :=
  (c.histories run.hosted).agrees c.locations (observed c.closed run)

/-- Recover the source result under the decisions actually
    taken along this scheduled prefix, including split workers. -/
theorem actual (inputs : aligned c.worker xs) (h : c.assumptions xs mem)
    (run : Recorded (driven driver c.original.graph cfg policy vote) Prod.fst
      (c.start xs mem).1 ((c.start xs mem).2,host) ticks log (.returned stop hs bs) (w,last)) :
    Answer c.original (keys (chosen c.jobs log)) policy xs mem stop w.memory ∧ last = host := by
  have selected_ : chosen c.jobs log ∈ subsets c.jobs := selected _
  exact (c.cases _ selected_).observed inputs (h _ selected_) run (c.matched run)

theorem possibilities (h : c.assumptions xs mem) :
    (∃ ds, ds.Sublist (keys c.jobs) ∧ Produced src root policy ds xs mem value final) ↔
      ∃ vote, Executes c.original policy driver cfg host vote xs mem value final := by
  constructor
  · rintro ⟨ds,ok,source⟩
    obtain ⟨j,yes,rfl⟩ := (keys_iff c.jobs).mp ((sublist _).mpr ok)
    exact ⟨_,((c.cases j yes).fixed_iff (h j yes)).mp source⟩
  · rintro ⟨vote,align,ticks,slots,hs,bs,w,done,rfl,words,_⟩
    obtain ⟨log,run⟩ := hosted_log done
    obtain ⟨⟨v,ss,source,eq,out,_⟩,_⟩ := c.actual align h run
    obtain ⟨status,rfl⟩ := Machine.Stop.returned.inj eq
    cases emitted.unique words out status
    have selected_ : chosen c.jobs log ∈ subsets c.jobs := selected _
    exact ⟨_,(sublist _).mp ((keys_iff c.jobs).mpr ⟨_,selected_,rfl⟩),source⟩

/-- The varying host may consult the entire activation and the
    scheduler tick. Its possible outputs are exactly the lexical
    results for subsets of declared denials, across all schedules. -/
theorem results (c : Catalog src compiled root target nominal) (h : c.assumptions xs mem) :
    Produces src root c.parents policy xs mem v final ↔ HostResult compiled target policy driver cfg host xs mem v final := by
  have worker := c.original.lexical.selected
  simp at worker
  simpa [Produces,parents,c.original.resolved,c.parsed,HostResult,c.original.built,c.original.selected,worker,Executes] using
    c.possibilities (policy := policy) (cfg := cfg) (driver := driver) (host := host) (value := v) (final := final) h

end Catalog

end ViveProofs.Scheduling.Admission.Groups
