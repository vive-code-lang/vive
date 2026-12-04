-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Interruptions
import ViveProofs.Expressions.Resources.Divergence

/-! Public observations of a value client with resources. The input
    condition and each possible observation are defined on the
    captured text. A blocked request exposes its entire final world.
    A supplied fault exposes the original diagnostic and host state.
    For inert suspended callers the fault memory is exact as well. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

open Reference
variable {oracle : Provider.Oracle σ}

inductive Observation (σ : Type) where
  | result (ok : Bool) (slots : Slots) (mem : Memory) (host : σ)
  | fault (message : String) (host : σ)
  | blocked (mem : Memory) (host : σ)
  | diverges

def Text.protocol (t : Text) (name : String) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (args : Slots) (m : Memory) (h : σ) : Observation σ → Prop
  | .result ok slots n k => t.produces policy oracle name args m h ok slots n k
  | .fault msg k => ∃ n, t.issue policy oracle name args m h (.fault msg) n k
  | .blocked n k => t.issue policy oracle name args m h .blocked n k
  | .diverges => t.diverges policy oracle name args m h

def deployed (t : Text) (name : String) (compiled : Result Checked) (target : String) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (args : Slots) (m : Memory) (h : σ) : Observation σ → Prop
  | .result ok slots n k => CompiledEmits t.program compiled name target policy oracle args m h ok slots n k
  | .fault msg k => ∃ n, CompiledIncident compiled target policy oracle args m h (.fault msg) n k
  | .blocked n k => CompiledIncident compiled target policy oracle args m h .blocked n k
  | .diverges => CompiledDiverges compiled target policy oracle args m h

structure Protocol (c : Certificate t compiled name target) : Prop where
  roles : Roles c.verified
  reports : Reports c.verified

def Certificate.protocol (c : Certificate t compiled name target) : Result (PLift (Protocol c)) := do
  let roles ← c.verified.roles
  let reports ← c.verified.reports
  return ⟨⟨roles.down,reports.down⟩⟩

theorem Protocol.compiled_iff {c : Certificate t compiled name target} (proof : Protocol c) (valid : t.accepts name args oracle) :
    t.protocol name policy oracle args m h obs ↔ deployed t name compiled target policy oracle args m h obs := by
  have supplied := (c.accepts_iff proof.roles).mp valid
  cases obs with
  | result => exact c.emits_iff supplied
  | fault => exact c.faults_iff proof.reports supplied
  | blocked => exact c.blocks_iff proof.reports supplied
  | diverges => exact c.diverges_iff supplied

theorem Protocol.same {c : Certificate t left name first} {d : Certificate t right name second}
    (a : Protocol c) (b : Protocol d) (valid : t.accepts name args oracle) :
    deployed t name left first policy oracle args m h obs ↔ deployed t name right second policy oracle args m h obs :=
  (a.compiled_iff valid).symm.trans (b.compiled_iff valid)

def Certificate.inert (c : Certificate t compiled name target) :=
  decide (Lexical.Owned.Exact.InertContexts c.meaning.program c.verified.labels.workers c.verified.notes)

theorem Protocol.incident_iff {c : Certificate t compiled name target} (proof : Protocol c)
    (inert : c.inert) (valid : t.accepts name args oracle) :
    t.issue policy oracle name args m h cause n k ↔ CompiledIncident compiled target policy oracle args m h cause n k :=
  c.incident_iff proof.reports ((c.accepts_iff proof.roles).mp valid) (of_decide_eq_true inert)

end ViveProofs.Expressions.Resources
