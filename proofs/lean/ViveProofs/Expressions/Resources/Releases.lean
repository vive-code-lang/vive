-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Protocol
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition.Check

/-! At a fault, each suspended lexical caller releases the values
    it still holds. The source computes these from its inputs,
    previous public replies and the pending operation. Unwinding
    visits the callers from innermost to outermost. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

open Reference Lexical.Owned.Exact
open Interruption (SupplyFailure)
variable {o : Provider.Oracle σ}

private theorem failure : Failed g policy o key args m h msg out k ↔ SupplyFailure g policy o key args m h (.fault msg) out k := by
  constructor
  · rintro ⟨q,found,local_,run⟩
    exact .worker found (by simp [local_]) (Provider.Interrupted.fault_iff.mpr run)
  · intro failed_
    cases failed_ with
    | worker f loc ran => exact ⟨_,f,by simpa using loc,Provider.Interrupted.fault_iff.mp ran⟩

private theorem suppliers {c : Verified src g n name} (h : Reports c) :
    Failed src.suppliers policy o = Failed c.labels.workers policy o := by
  funext key args m k msg out st
  apply propext
  rw [failure,failure,h.supplier policy o]

def Meaning.fault (src : Meaning) (policy : RunPolicy) (oracle : Provider.Oracle σ) :=
  Disposition.Fault src.program (src.supply policy oracle) (Failed src.suppliers policy oracle) (Disposition.lexical src.program)

def Text.fault (doc : Text) (policy : RunPolicy) (oracle : Provider.Oracle σ) (name : String) (args : Slots) (m : Memory) (h : σ)
    (msg : String) (n : Memory) (k : σ) :=
  ∃ src, doc.read name = .ok src ∧ src.fault policy oracle name args m h msg n k

def Certificate.ordered (c : Resources.Certificate t built name target) :=
  decide (Disposition.Valid c.meaning.program c.verified.labels.workers c.verified.notes)

theorem Protocol.ordered_iff {c : Resources.Certificate t built name target} (proof : Protocol c)
    (order : c.ordered) (valid : t.accepts name args o) :
    t.fault policy o name args m h why n k ↔ CompiledIncident built target policy o args m h (.fault why) n k := by
  have input := (c.accepts_iff proof.roles).mp valid
  let ctx := c.verified.session policy input.1 input.2 m h
  simp only [Text.fault,c.read,Except.ok.injEq,exists_eq_left',c.compiled_incident]
  rw [←proof.reports.outer,Provider.Interrupted.fault_iff]
  unfold Meaning.fault Meaning.supply
  rw [c.verified.providers _ policy o,suppliers proof.reports]
  exact Disposition.certified c.verified.family ctx (c.meaning.program.value c.verified.included) (of_decide_eq_true order)

end ViveProofs.Expressions.Resources
