-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Infinite
import ViveProofs.Scheduling.Admission.Total

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Interleaving
open Vive.Compiler.Correspondence.Lexical (Denials)
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned Actuals)
open Vive.Compiler.Correspondence.Scheduling (driven Diverges)
open Vive.Runtime.Service (RunOptions)

namespace Catalog
variable (c : Catalog src compiled root target) {driver : Hosted.Driver σ}

abbrev initial (xs : Actuals) (mem : Memory) (host : σ) := ((c.start xs mem).1,(c.start xs mem).2,host)

def exhausted (policy : RunPolicy) (missed : Denials) (xs : Actuals) (mem : Memory) :=
  let p := Vive.Compiler.Correspondence.Lexical.Borrowed.Program.ofModule c.original.front.checked
  ∀ fuel, (p.serial policy missed).evaluate fuel root xs mem = none

theorem exhausted_iff : c.exhausted policy missed xs mem ↔ ¬Terminates src root policy missed xs mem := by
  let p := (Vive.Compiler.Correspondence.Lexical.Borrowed.Program.ofModule c.original.front.checked).serial policy missed
  constructor
  · rintro no ⟨v,last,_,at_,ran⟩
    rw [c.original.original] at at_
    cases at_
    obtain ⟨fuel,trace,result⟩ := Vive.Compiler.Correspondence.Lexical.Borrowed.Program.evaluate_iff.mp ran
    rw [no fuel] at result
    contradiction
  · intro never fuel
    change p.evaluate fuel root xs mem = none
    cases h : p.evaluate fuel root xs mem with
    | none => rfl
    | some reply =>
      obtain ⟨tr,v,m⟩ := reply
      have got : p.produces root xs mem v m :=
        Vive.Compiler.Correspondence.Lexical.Borrowed.Program.evaluate_iff.mpr ⟨fuel,tr,h⟩
      exact (never ⟨v,m,_,c.original.original,got⟩).elim

def Unfinished (policy : RunPolicy) (xs : Actuals) (mem : Memory) :=
  ∃ missed, Pattern c.keys missed ∧ c.exhausted policy missed xs mem

theorem unfinished_iff : c.Unfinished policy xs mem ↔ ¬c.Total policy xs mem := by
  constructor
  · rintro ⟨m,allow,never⟩ total
    exact c.exhausted_iff.mp never (total m allow)
  · intro not_
    apply Classical.byContradiction
    intro no
    apply not_
    intro m allow
    apply Classical.byContradiction
    exact fun never => no ⟨m,allow,c.exhausted_iff.mpr never⟩

/-- If one source decision pattern has no finite result, fixing
    that same pattern at the host leaves a live tree after every
    finite sequence of worker selections. -/
theorem unending (inputs : aligned c.worker xs) (valid : c.memory xs mem) (allowed : Pattern c.keys missed)
    (exhaust : c.exhausted policy missed xs mem) :
    ∃ key ∈ c.choices, c.caseKeys key = missed ∧
      Endless driver c.original.graph cfg policy (choose key) (c.initial xs mem host) := by
  obtain ⟨key,hit,rfl⟩ := c.pick allowed
  refine ⟨key,hit,rfl,?_⟩
  intro ticks
  obtain ⟨t,w,b,run⟩ := c.ready (driver := driver) (cfg := cfg) (policy := policy) (vote := choose key)
    (host := host) (ticks := ticks) (mem := mem) inputs
  refine ⟨(t,w,b),run,?_⟩
  cases t <;> try rfl
  exact (c.exhausted_iff.mp exhaust (c.resolves hit inputs valid ⟨_,_,_,_,run⟩)).elim

/-- Exact agreement between absence of a finite lexical answer
    for some admission pattern and an actual infinite live
    execution under some host and worker selections. -/
theorem diverges_iff (inputs : aligned c.worker xs) (valid : c.memory xs mem) :
    c.Unfinished policy xs mem ↔ ∃ vote, Diverges (driven driver c.original.graph cfg policy vote) (c.initial xs mem host) := by
  constructor
  · rintro ⟨missed,ok,ex⟩
    obtain ⟨key,_,_,always⟩ := c.unending (driver := driver) (cfg := cfg) (host := host) inputs valid ok ex
    exact ⟨choose key,always.infinite⟩
  · rintro ⟨vote,inf⟩
    apply c.unfinished_iff.mpr
    intro source
    obtain ⟨n,all⟩ := ((c.total_iff (driver := driver) (cfg := cfg) (host := host) valid).mp source).2
    obtain ⟨ts,length,more⟩ := live_prefix inf n
    exact more ((all ts).mp (Nat.le_of_eq length.symm) vote)

end Catalog

end ViveProofs.Scheduling.Admission
