-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Choices

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep (Activation Tick Path Finite start)
open History (Plain Offer Replayed transport anonymous stream sequence votes pack Reads)
variable {src : Lexical.Borrowed.Program} {pol : RunPolicy} {base : Provider.Oracle σ}
open History (byName)

def Episode (src : Lexical.Borrowed.Program) (pol : RunPolicy) (base : Provider.Oracle σ) (name : String) (xs : Actuals)
    (m : Memory) (h : σ) (log : History.Record) (v : Option Packet) (n : Memory) (k : σ) :=
  Lexical.SmallStep.Finite (labelled src pol base byName) (Lexical.SmallStep.start src name xs) (m,log,h) v (n,[],k)

theorem named_iff :
    (source src pol base).produces name xs (m,b,h) v (n,r,k) ↔
      ∃ log, b = pack (votes log) r ∧ Episode src pol base name xs m h log v n k := by
  rw [←Lexical.SmallStep.returns_iff]
  change Lexical.SmallStep.Finite (voted src pol base stream) (Lexical.SmallStep.start src name xs) _ _ _ ↔ _
  rw [←unlabelled]
  constructor
  · intro h
    obtain ⟨log,read,go⟩ := transport (replace (g := byName)) h
    exact ⟨log,History.stream_iff.mp read,go log [] (by simp)⟩
  · rintro ⟨log,eq,h⟩
    obtain ⟨ls,names,run⟩ := transport (replace (g := anonymous stream)) h
    have same : log = ls := by simpa [decision] using names
    exact run _ _ (History.stream_iff.mpr (same ▸ eq))

end ViveProofs.Scheduling.Admission.Dynamic.External
