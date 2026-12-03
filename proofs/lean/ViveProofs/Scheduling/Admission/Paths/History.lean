-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Paths.Transport
import ViveProofs.Scheduling.Copies.Recording

namespace ViveProofs.Scheduling.Admission.Paths
open Vive.Core Reference

open Interleaving
open Scheduler (Activation Task World)
open Vive.Compiler.Correspondence.Tasks.History (Stamp Recorded hosted_log)
open Vive.Compiler.Correspondence.Scheduling (driven)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Groups (Saw)

private theorem status (b : Copies.Projection copies graph) (t : Task) : issued (b.task t) = issued t := by cases t <;> rfl

private theorem issued_iff (b : Copies.Projection copies graph) (members : Copies.Members copies log) :
    Saw (log.map b.mark) real v ↔ ∃ old, Saw log old v ∧ b.leaf old = real := by
  constructor
  · rintro ⟨_,m,cut,at_,done⟩
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp m
    change b.task e.before = .active real at cut
    cases tag : e.before <;> rw [tag] at cut <;> cases cut
    rename_i a
    rw [b.gate_eq (members e h _ tag)] at at_
    exact ⟨_,⟨e,h,tag,at_,(status b e.after).symm.trans done⟩,rfl⟩
  · rintro ⟨a,⟨e,h,tag,at_,done⟩,rfl⟩
    exact ⟨b.mark e,List.mem_map_of_mem h,congrArg b.task tag,by rwa [b.gate_eq (members e h _ tag)],(status b e.after).trans done⟩

namespace Certificate
variable (c : Certificate src compiled root target nominal) {d : Hosted.Driver σ}

abbrev start (xs : Actuals) (mem : Memory) := Runnable.boot c.worker (Lexical.arguments c.worker xs) mem

abbrev log (d : Hosted.Driver σ) cfg policy vote (xs : Actuals) (mem : Memory) (host : σ) :=
  Recorded (driven d c.graph cfg policy vote) Prod.fst (c.start xs mem).1 ((c.start xs mem).2,host)

abbrev copyLog (d : Hosted.Driver σ) cfg policy vote (xs : Actuals) (mem : Memory) (host : σ) :=
  Recorded (driven (c.projection.provider d) c.groups.original.graph cfg policy (c.projection.choices vote))
    Prod.fst (c.groups.start xs mem).1 ((c.groups.start xs mem).2,host)

/-- Recover the specific qualified activation at every turn,
    retaining the original chronology and the selected final tree. -/
theorem history (fit : aligned c.worker xs) (r : c.log d cfg policy vote xs m h ticks actual u z) :
    ∃ marks t, c.copyLog d cfg policy vote xs m h ticks marks t z ∧ actual = marks.map c.projection.mark ∧ u = c.projection.task t := by
  obtain ⟨t,y,run⟩ := c.groups.ready (driver := c.projection.provider d) (cfg := cfg) (policy := policy) (mem := m)
    (host := h) (ticks := ticks) (vote := c.projection.choices vote) (c.fits.mp fit)
  obtain ⟨marks,copied⟩ := hosted_log run
  have step := c.projection.recorded c.located copied
  simp only [log,start,c.initial] at r
  obtain ⟨same,tree,rfl⟩ := r.unique step
  exact ⟨marks,t,copied,same,tree⟩

def decision (marks : List Stamp) (key : Key) (worker : Activation) (accepted : Bool) :=
  ∃ a, (key,Groups.point a) ∈ c.groups.jobs ∧ Saw marks a accepted ∧ c.projection.leaf a = worker

def denied (marks : List Stamp) := Groups.keys (Groups.chosen c.groups.jobs marks)

theorem denied_iff : key ∈ c.denied marks ↔ ∃ a, c.decision marks key a false := by
  rw [denied,Groups.deniedKey]
  constructor
  · rintro ⟨a,mem,seen⟩
    exact ⟨_,a,mem,seen,rfl⟩
  · rintro ⟨_,a,mem,seen,_⟩
    exact ⟨a,mem,seen⟩

theorem decisions (run : c.copyLog d cfg policy vote xs m h ticks marks t z) :
    Saw (marks.map c.projection.mark) a bit ↔ ∃ key, c.decision marks key a bit := by
  rw [issued_iff c.projection (Copies.members c.located run)]
  constructor
  · rintro ⟨old,hit,rfl⟩
    have linked := (c.groups.histories run.hosted).linked hit
    have mem := c.groups.locations _ (hit.point linked.1)
    obtain ⟨⟨key,pt⟩,chosen,rfl⟩ := List.mem_map.mp mem
    exact ⟨key,old,chosen,hit,rfl⟩
  · rintro ⟨_,old,_,hit,eq⟩
    exact ⟨old,hit,eq⟩

/-- Explain a completed invocation using the launches in its
    actual chronological history. A named refusal is backed by
    a declined physical dispatch on the corresponding call path. -/
theorem actual (fit : aligned c.worker xs) (ok : c.assumptions xs m)
    (r : c.log d cfg policy vote xs m h ticks events (.returned stop held banks) (w,last)) :
    ∃ marks, c.copyLog d cfg policy vote xs m h ticks marks (.returned stop held banks) (w,last) ∧
      events = marks.map c.projection.mark ∧
      (∀ a bit, Saw events a bit ↔ ∃ key, c.decision marks key a bit) ∧
      Answer c.groups.original (c.denied marks) policy xs m stop w.memory ∧ last = h := by
  obtain ⟨marks,t,copied,rfl,eq⟩ := c.history fit r
  cases t <;> cases eq
  exact ⟨marks,copied,rfl,fun _ _ => c.decisions copied,c.groups.actual (c.fits.mp fit) ok copied⟩

end Certificate

end ViveProofs.Scheduling.Admission.Paths
