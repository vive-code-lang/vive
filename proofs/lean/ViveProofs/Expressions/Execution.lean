-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Components
import ViveProofs.Expressions.Packages.Execution
import Vive.Compiler.Correspondence.Lexical.SmallStep.Validation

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

open Lexical.SmallStep

def Accepted (source : Result Lexical.Borrowed.Program) (name : String) (xs : Actuals) (nominal : Bool) :=
  ∃ p d, source = .ok p ∧ p name = some d ∧ (d.decl.params.read xs).isSome ∧ (nominal → d.decl.accepts xs)

def Unending (source : Result Lexical.Borrowed.Program) (name : String) (xs : Actuals) (policy : RunPolicy) (m : Memory) :=
  ∃ p, source = .ok p ∧ Diverges (p.serial policy) name xs m

def Unfinished (source : Result Lexical.Borrowed.Program) (name : String) (xs : Actuals) (policy : RunPolicy) (m : Memory) :=
  ∃ p, source = .ok p ∧ Exhausted (p.serial policy) name xs m

variable {nominal enabled : Bool} {format : α → Lexical.Encoding} {select : Views.Selector}

theorem accepted_iff (cert : Views.Translation meaning src built name target enabled nominal format select) :
    Accepted (src.map meaning) name xs nominal ↔ Inputs cert.lexical xs := by
  have found : (meaning cert.front) name = some cert.lexical.entry.defn := cert.lexical.entry.body
  simp [Accepted,Inputs,cert.original,found,cert.lexical.entry.valid.carriers.aligned]

theorem hosted_progress (cert : Views.Translation meaning src built name target true nominal format select)
    (input : Accepted (src.map meaning) name xs nominal) (host : Lexical.HostFrame.conforms cert.graph oracle)
    (open_ : Responsive cert.graph oracle) :
    ∃ p, src.map meaning = .ok p ∧ Ready ((p.serial policy).on (.host true oracle)) name xs a :=
  ⟨_,cert.original,hosted_ready cert.lexical ((accepted_iff cert).mp input) (fun _ => host) (fun _ => open_)⟩

variable (cert : Views.Translation meaning src built name target false nominal format select)
  (input : Accepted (src.map meaning) name xs nominal)
include cert input

theorem progress : ∃ p, src.map meaning = .ok p ∧ Ready (p.serial policy) name xs m :=
  ⟨_,cert.original,ready cert.lexical ((accepted_iff cert).mp input)⟩

theorem exhausted_iff : Unfinished (src.map meaning) name xs policy m ↔ Unending (src.map meaning) name xs policy m := by
  simpa [Unfinished,Unending,cert.original] using
    (infinite_iff (mem := m) (policy := policy) cert.lexical ((accepted_iff cert).mp input)).symm

end ViveProofs.Expressions.Execution
