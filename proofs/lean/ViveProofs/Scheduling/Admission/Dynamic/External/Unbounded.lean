-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Outcomes
import ViveProofs.Scheduling.Admission.Dynamic.External.Infinite

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Scheduling (driven Diverges)

def Unbounded (src : Result Lexical.Borrowed.Program) (name : String) (poll : Poller σ) (pol : RunPolicy)
    (xs : Actuals) (m : Memory) (h : σ) := ∃ p b, src = .ok p ∧ Infinite p pol poll name xs (m,b,h)

def Running (compiled : Result Checked) (target : String) (d : Hosted.Driver σ) (cfg : RunOptions)
    (pol : RunPolicy) (xs : Actuals) (m : Memory) (h : σ) := AtRoot compiled target fun graph q =>
  ∃ vote, Diverges (driven d graph cfg pol vote) (Session.boot graph cfg pol q (Lexical.Borrowed.callArgs xs (resultWidth q)) m d h).begin_

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (separated : c.workers.Coherent xs poll) (fit : aligned c.workers.proc xs)

include c ok separated fit

/-- Some real voter and worker order admits an infinite live
    path exactly when a source stream can run or wait forever. -/
theorem unbounded (service : Supplies c.graph c.workers.names d poll) :
    Unbounded (src.map meaning) name poll pol xs m h ↔ Running compiled target d cfg pol xs m h := by
  rw [Running,c.at_root]
  simp only [Unbounded,c.origin,Except.ok.injEq]
  constructor
  · rintro ⟨_,b,rfl,go⟩
    exact (c.workers.possible_iff ok service separated fit).mp ⟨b,go⟩
  · intro inf
    obtain ⟨b,go⟩ := (c.workers.possible_iff ok service separated fit).mpr inf
    exact ⟨_,b,rfl,go⟩

omit separated in
theorem word_unbounded (apart : c.workers.Separated xs) (coverage : WordService.covers layouts c.graph) (gen : WordService.Generator σ) :
    Unbounded (src.map meaning) name (WordService.build layouts gen) pol xs m h ↔
      Running compiled target (driver (WordService.build layouts gen)) cfg pol xs m h :=
  c.unbounded ok (c.workers.outer apart) fit (WordService.realizes coverage gen)

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
