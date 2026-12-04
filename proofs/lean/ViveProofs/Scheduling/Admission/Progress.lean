-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Possibilities

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Interleaving
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Vive.Compiler.Correspondence.Tasks.History (Recorded hosted_log)
open Vive.Compiler.Correspondence.Scheduling (driven)
open Vive.Runtime.Service (RunOptions)
open Scheduler (Activation)

private theorem original_worker : Mask.proc [] q = q := Mask.kept [] rfl

private theorem original_graph : Mask.graph [] p = p := by
  have id_ : Mask.proc [] = id := funext fun _ => original_worker
  simp [Mask.graph,id_]

abbrev Votes := Nat → Activation → Bool

abbrev hosted (c : Translation src compiled root target nominal selection) (driver : Hosted.Driver σ) (cfg : RunOptions) (policy : RunPolicy) (host : σ)
    (xs : Actuals) (mem : Memory) (vote : Votes) (ticks : List Nat) :=
  Hosted.run driver c.graph cfg policy (boot c xs mem).1 ((boot c xs mem).2,host) ticks vote

def trial (c : Translation src compiled root target nominal selection) (mask : Mask) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals)
    (mem : Memory) (ticks : List Nat) :=
  Schedule.run (mask.graph c.graph) cfg policy (mask.task (boot c xs mem).1) (boot c xs mem).2 ticks

theorem Instance.live {c : Translation src compiled root target nominal selection} {driver : Hosted.Driver σ}
    (cert : Instance c [] []) (align : aligned c.lexical.entry.proc xs) :
    Runnable.Progress c.graph cfg policy c.lexical.entry.proc (Lexical.arguments c.lexical.entry.proc xs) mem driver host vote := by
  have same : cert.proc = c.lexical.entry.proc := (Instance.worker cert).trans original_worker
  have types := cert.typed (xs := xs) (by rwa [same])
  rw [←cert.same] at types
  obtain ⟨answers,accepts⟩ := Runnable.localProviders (driver := driver)
    (names := cert.parallel.scope.frame.names) cert.parallel.closed
  have actual := Runnable.ordinary (cfg := cfg) (policy := policy) (mem := mem) (host := host) (admit := vote)
    cert.parallel.scope cert.parallel.runnable types answers accepts
  rw [cert.same,same,original_graph] at actual
  exact actual

namespace Catalog
variable (c : Catalog src compiled root target nominal) {driver : Hosted.Driver σ}

abbrev run (driver : Hosted.Driver σ) (cfg : RunOptions) (policy : RunPolicy) (host : σ)
    (xs : Actuals) (mem : Memory) (vote : Votes) (ticks : List Nat) :=
  hosted c.original driver cfg policy host xs mem vote ticks

/-- The zero-denial certificate checks the original workers.
    Its progress proof is uniform over host admission functions. -/
theorem live (align : aligned c.worker xs) :
    Runnable.Progress c.original.graph cfg policy c.worker (Lexical.arguments c.worker xs) mem driver host vote := by
  exact Instance.live (c.instances none List.mem_cons_self) align

theorem ready (align : aligned c.worker xs) :
    ∃ t v z, c.run driver cfg policy host xs mem vote ticks = .ok (t,v,z) :=
  Runnable.Throughout.run (c.live align) ticks

def frozen (id : Option String) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals)
    (mem : Memory) (ticks : List Nat) :=
  trial c.original id.toList cfg policy xs mem ticks

theorem replay (align : aligned c.worker xs) :
    ∃ id ∈ c.choices, ∃ t v,
      Pattern c.keys (c.caseKeys id) ∧ c.run driver cfg policy host xs mem vote ticks = .ok (t,v,host) ∧
      c.frozen id cfg policy xs mem ticks =
        .ok (Mask.task id.toList t,v) := by
  obtain ⟨t,w,z,actual⟩ := c.ready (driver := driver) (cfg := cfg) (policy := policy)
    (mem := mem) (host := host) (vote := vote) (ticks := ticks) align
  obtain ⟨log,seen⟩ := hosted_log actual
  obtain ⟨hit,match_,names⟩ := c.identified seen
  obtain ⟨done,rfl⟩ := Mask.replay c.closed seen match_
  refine ⟨_,hit,t,w,?_,actual,?_⟩
  · simpa [events,remap] using names.pattern
  · exact done

end Catalog

end ViveProofs.Scheduling.Admission
