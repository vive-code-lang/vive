-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Occurrence
import ViveProofs.Scheduling.Admission.Dynamic.External.SourceRun

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep.Intent (seeks)

def Reaches (src : Result Lexical.Borrowed.Program) (name : String) (poll : Poller σ) (pol : RunPolicy)
    (xs : Actuals) (m : Memory) (h : σ) (f : Notice σ) :=
  ∃ p b, src = .ok p ∧ seeks (source p pol (settled poll)) (during poll (watch f)).intent name xs (m,b,h)

def Queries (compiled : Result Checked) (target : String) (d : Hosted.Driver σ) (cfg : RunOptions)
    (pol : RunPolicy) (xs : Actuals) (m : Memory) (h : σ) (f : Notice σ) :=
  AtRoot compiled target fun graph q => Occurred (Session.boot graph cfg pol q (Lexical.Borrowed.callArgs xs (resultWidth q)) m d h) f

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (separated : c.workers.Separated xs) (fit : aligned c.workers.proc xs)
include c ok separated fit

omit separated in
theorem requests (solo : outside c.graph) (free : c.workers.Protected xs) (service : Supplies c.graph c.workers.names d poll) (req : Notice σ) :
    Reaches (src.map meaning) name poll pol xs m h req ↔ Queries compiled target d cfg pol xs m h req := by
  rw [Queries,c.at_root]
  simp only [Reaches,c.origin,Except.ok.injEq]
  constructor
  · rintro ⟨_,b,rfl,go⟩
    exact (c.workers.requests ok service fit solo free req).mp ⟨b,go⟩
  · intro hit
    obtain ⟨b,go⟩ := (c.workers.requests ok service fit solo free req).mpr hit
    exact ⟨_,b,rfl,go⟩

theorem queries (service : Supplies c.graph c.workers.names d poll) (req : Notice σ) :
    Reaches (src.map meaning) name poll pol xs m h req ↔ Queries compiled target d cfg pol xs m h req :=
  c.requests ok fit separated.1 (c.workers.protected_ separated.2) service req

/-- Individual polls of a staged word provider are observable
    with their original arguments, memory and current host state,
    including any number of waits since the initial request. -/
theorem word_queries (coverage : WordService.covers layouts c.graph) (gen : WordService.Generator σ) (req : Notice σ) :
    Reaches (src.map meaning) name (WordService.build layouts gen) pol xs m h req ↔
      Queries compiled target (driver (WordService.build layouts gen)) cfg pol xs m h req :=
  c.queries ok separated fit (WordService.realizes coverage gen) req

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
