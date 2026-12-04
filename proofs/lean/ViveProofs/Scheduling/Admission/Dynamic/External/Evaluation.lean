-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Probe

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.SmallStep (returns_iff)
open Lexical.Borrowed (Actuals)

/-- Execute authored source with a budget for the lexical
    interpreter and a separate attempt count per native call. -/
def evaluateWith (votes : History.Plain τ) (src : Lexical.Borrowed.Program) (pol : RunPolicy) (poll : Poller σ)
    (sourceFuel attempts : Nat) (name : String) (xs : Actuals) (s : Stored τ σ) :=
  (Probe.finite src pol poll votes attempts).evaluate sourceFuel name xs s

theorem evaluatedWith {poll : Poller σ} {votes : History.Plain τ} {x z : Stored τ σ} (r : evaluateWith votes src pol poll n k name xs x = some (tr,v,z)) :
    (sourceWith src pol votes (settled poll)).produces name xs x v z := by
  have hit : (Probe.finite src pol poll votes k).produces name xs x v z := Lexical.Borrowed.Program.evaluate_iff.mpr ⟨n,tr,r⟩
  exact returns_iff.mp (Probe.sound (returns_iff.mpr hit))

/-- Both budgets exist for every finite result, even with
    arbitrarily many calls and finite waits of different lengths. -/
theorem evaluateWith_iff {poll : Poller σ} {votes : History.Plain τ} {x z : Stored τ σ} :
    (∃ n k tr, evaluateWith votes src pol poll n k name xs x = some (tr,v,z)) ↔
      (sourceWith src pol votes (settled poll)).produces name xs x v z := by
  constructor
  · rintro ⟨_,_,_,run⟩
    exact evaluatedWith run
  · intro r
    obtain ⟨k,enough⟩ := Probe.bounded (returns_iff.mpr r)
    have hit : (Probe.finite src pol poll votes k).produces name xs x v z := returns_iff.mp (enough k (by omega))
    obtain ⟨n,tr,done⟩ := Lexical.Borrowed.Program.evaluate_iff.mp hit
    exact ⟨n,k,tr,done⟩

abbrev evaluate {σ : Type} := evaluateWith (σ := σ) History.stream

theorem evaluated {poll : Poller σ} {x z : Store σ} (r : evaluate src pol poll n k name xs x = some (tr,v,z)) :
    (source src pol (settled poll)).produces name xs x v z := evaluatedWith r

theorem evaluate_iff {poll : Poller σ} {x z : Store σ} :
    (∃ n k tr, evaluate src pol poll n k name xs x = some (tr,v,z)) ↔
      (source src pol (settled poll)).produces name xs x v z := evaluateWith_iff

end ViveProofs.Scheduling.Admission.Dynamic.External
