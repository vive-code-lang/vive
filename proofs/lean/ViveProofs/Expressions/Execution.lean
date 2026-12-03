-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Components
import ViveProofs.Expressions.Packages.Execution
import Vive.Compiler.Correspondence.Lexical.SmallStep.Source

/-! Execute lexical control by individual transitions. The transition
    enters a local call with its actuals and resumes its caller on
    completion. A returned packet and state are the same observations
    as in the fuelled interpreter and the selected Reference worker. -/
namespace ViveProofs.Expressions.Execution
open Vive.Core Vive.Compiler.Correspondence

open Reference
open Lexical (Packet)
open Lexical.Borrowed (Actuals)

def Returns (source : Result Lexical.Borrowed.Program) (name : String) (xs : Actuals) (policy : RunPolicy)
    (m : Memory) (val : Option Packet) (s : Memory) :=
  ∃ p, source = .ok p ∧ Lexical.SmallStep.Returns (p.serial policy) name xs m val s

def Receives (source : Result Lexical.Borrowed.Program) (name : String) (xs : Actuals) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (a : Memory × σ) (val : Option Packet) (z : Memory × σ) :=
  ∃ p, source = .ok p ∧ Lexical.SmallStep.Returns ((p.serial policy).on (.host true oracle)) name xs a val z

theorem evaluation_iff : Returns source name xs policy m val s ↔ Views.Evaluated source name xs policy m val s := by
  simp [Returns,Views.Evaluated,Lexical.SmallStep.finite]

variable {α : Type} {src : Result α} {meaning : α → Lexical.Borrowed.Program}

theorem selected_iff (cert : Views.Translation meaning src built name target) :
    Returns (src.map meaning) name xs policy m val s ↔ Views.CompiledEmits built target xs policy m val s :=
  evaluation_iff.trans cert.evaluate_iff

theorem hosted_iff (cert : Views.Translation meaning src built name target true) (valid : Lexical.HostFrame.conforms cert.graph oracle) :
    Receives (src.map meaning) name xs policy oracle a val z ↔ Views.Runs built target xs policy oracle a val z := by
  rw [←cert.hosted_iff valid]
  simp only [Receives,Views.Receives,Lexical.SmallStep.returns_iff]

theorem manifest_iff (cert : Packages.Resolved t.read built name target) (allowed : Packages.Text.accepts t name xs) :
    Returns t.program name xs policy m val s ↔ t.emits built name target xs policy m val s :=
  evaluation_iff.trans (Packages.Resolved.emits_iff cert allowed)

end ViveProofs.Expressions.Execution
