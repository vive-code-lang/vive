-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Diagnostic
import ViveProofs.Scheduling.Admission.Dynamic.External.SourceRun

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)

theorem Supplies.silent {poll : Poller σ} (no : ∀ l args m h out k, ¬ immediate poll l args m h out k) :
    Supplies p names (driver poll) poll where
  linked := driver.linked _
  replies := by
    intro n _ q found local_ args m x out y run _
    obtain ⟨_,leaf⟩ := Option.isSome_iff_exists.mp local_
    have sel : Machine.findProc p n = .ok q := by rw [Machine.findProc,found]
    rw [driver.linked _ sel leaf] at run
    exact (no _ _ _ _ _ _ run).elim
  words := by
    intro _ _ _ _ _ _ _ _ _ run
    exact (no _ _ _ _ _ _ run).elim

def Diagnostics (src : Result Lexical.Borrowed.Program) (name : String) (poll : Poller σ) (pol : RunPolicy)
    (xs : Actuals) (m : Memory) (h : σ) (msg : String) :=
  ∃ p b, src = .ok p ∧ Diagnostic p pol poll name xs (m,b,h) msg

def Failing (compiled : Result Checked) (target : String) (d : Hosted.Driver σ) (cfg : RunOptions)
    (pol : RunPolicy) (xs : Actuals) (m : Memory) (h : σ) (msg : String) :=
  AtRoot compiled target fun graph q => Fails (Session.boot graph cfg pol q (Lexical.Borrowed.callArgs xs (resultWidth q)) m d h) msg

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (separated : c.workers.Coherent xs poll) (fit : aligned c.workers.proc xs)
include c ok separated fit

omit separated in
/-- From source documents and supplier behavior alone, the
    indicated errors are exactly the diagnostics some execution
    of the selected hosted scheduler can report. -/
theorem problems (free : c.workers.Shareable xs poll) (service : Supplies c.graph c.workers.names d poll) :
    Diagnostics (src.map meaning) name poll pol xs m h msg ↔ Failing compiled target d cfg pol xs m h msg := by
  rw [Failing,c.at_root]
  simp only [Diagnostics,c.origin,Except.ok.injEq]
  constructor
  · rintro ⟨_,b,rfl,go⟩
    exact (c.workers.problems ok service fit free).mp ⟨b,go⟩
  · intro hit
    obtain ⟨b,go⟩ := (c.workers.problems ok service fit free).mpr hit
    exact ⟨_,b,rfl,go⟩

theorem diagnostics (service : Supplies c.graph c.workers.names d poll) :
    Diagnostics (src.map meaning) name poll pol xs m h msg ↔ Failing compiled target d cfg pol xs m h msg :=
  c.problems ok fit (c.workers.shareable separated) service

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
