-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Supplier

/-! Resolve a provider by retaining its recorded reply at each
    invocation. The restriction preserves the original contract
    and is functional even at a repeated occurrence of a call. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
abbrev Tape (α : Type) := Nat → Option α
abbrev Responses (σ : Type) := Tape (Effect × σ)

def resolve (oracle : Provider.Oracle σ) (choices : Responses σ) : Provider.Oracle (σ × Nat) :=
  fun leaf slots mem before ret after_ => oracle leaf slots mem before.1 ret after_.1 ∧
    choices before.2 = some (ret,after_.1) ∧ after_.2 = before.2+1

namespace resolve
variable {oracle : Provider.Oracle σ} {choices : Responses σ}

theorem forget (h : resolve oracle choices key args mem before val after_) : oracle key args mem before.1 val after_.1 := h.1

theorem recorded (h : oracle key args mem st val next) (choice : choices i = some (val,next)) :
    resolve oracle choices key args mem (st,i) val (next,i+1) := ⟨h,choice,rfl⟩

theorem functional : Provider.Functional (resolve oracle choices) := by
  intro _ _ _ _ left right a b x y
  obtain ⟨rfl,h⟩ := Prod.mk.inj (Option.some.inj (x.2.1.symm.trans y.2.1))
  exact ⟨rfl,Prod.ext h (x.2.2.trans y.2.2.symm)⟩

theorem valid {enabled : Bool} (ok : Lexical.Launch.supplies g arbiter (enabled → Lexical.HostFrame.conforms g oracle)) :
    Lexical.Launch.supplies g arbiter (enabled → Lexical.HostFrame.conforms g (resolve oracle choices)) := by
  have offered : enabled → Lexical.HostFrame.conforms g (resolve oracle choices) := by
    intro en n f hit args m state val out width call
    exact (Lexical.Launch.supplies.rest ok) en hit width call.1
  cases arbiter
  · exact offered
  · exact ⟨ok.1,offered⟩

end resolve

end ViveProofs.Expressions.Progress
