-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Program
import Vive.Core.Reference.Typing.Progress

/-! A closed declaration can run against any provider. Every
    reachable instruction step belongs to the ordinary interpreter.
    The choice of provider therefore cannot affect a finite prefix,
    an infinite run, or the reason for exhausting a fuel budget. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical (resultWidth)
open Lexical.Borrowed (Certificate callArgs start)
open ViveProofs.Divergence (Diverges)
variable {c : Certificate p g name target denials false nominal format}
  {oracle : Provider.Oracle σ} (input : Lexical.SmallStep.Inputs c xs)
include input

theorem advance (path : Provider.Prefix g policy oracle c.entry.proc (callArgs xs (resultWidth c.entry.proc)) m h f ks mem st) :
    ∃ next, Machine.advance g policy f ks mem = .ok next := by
  rcases Lexical.SmallStep.Requested.prepared c input (by simp [Lexical.Launch.supplies]) path with yes|waiting
  · exact yes
  · exact (Lexical.SmallStep.Requested.closed c input ⟨_,_,_,_,path,waiting⟩).elim

private theorem sameStep (path : Provider.Prefix g policy oracle c.entry.proc (callArgs xs (resultWidth c.entry.proc)) m st f ks mem state)
    (step : Provider.Step g policy oracle f ks mem state next host) : Machine.advance g policy f ks mem = .ok next ∧ host = state := by
  cases step with
  | ordinary go => exact ⟨go,rfl⟩
  | foreign call =>
    obtain ⟨_,go⟩ := advance input path
    exact (call.no_ordinary _ _ go).elim

theorem independent {alt : Provider.Oracle τ} (src : Diverges g policy oracle (entry c.entry.proc xs m state)) :
    Diverges g policy alt (entry c.entry.proc xs m host) := by
  let reachable := fun a : ViveProofs.Divergence.Configuration τ =>
    Provider.Prefix g policy oracle c.entry.proc (callArgs xs (resultWidth c.entry.proc)) m state a.frame a.stack a.memory state ∧
      Diverges g policy oracle ⟨a.frame,a.stack,a.memory,state⟩
  apply Diverges.coinduct (live := reachable) ⟨.begin,src⟩
  rintro ⟨f,ks,mem,h⟩ ⟨path,run⟩
  obtain ⟨⟨q,ls,z,st⟩,move,rest⟩ := run.tail
  obtain ⟨go,eq⟩ := sameStep input path move
  change st = state at eq
  subst st
  exact ⟨⟨q,ls,z,h⟩,.ordinary go,path.next move,rest⟩

theorem provider_iff :
    Lexical.SmallStep.Diverges (p.serial policy denials) name xs mem ↔
      Diverges g policy oracle (entry c.entry.proc xs mem host) :=
  (ordinary_iff c input).trans ⟨independent input,independent input⟩

def diagnostic := "value execution exhausted its instruction fuel"

theorem exhaustion (h : Machine.exec g policy budget (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem = .error msg) :
    msg = diagnostic :=
  Typed.only_exhaustion (advance input) h

theorem outcome (budget : Nat) :
    Machine.exec g policy budget (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem = .error diagnostic ∨
    ∃ v slots last, Machine.exec g policy budget (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem = .ok (.returned (format.flag v) slots,last)
      ∧ Lexical.SmallStep.Returns (p.serial policy denials) name xs mem v last ∧ Lexical.Borrowed.output c.entry.profile xs v slots := by
  cases h : Machine.exec g policy budget (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem with
  | error m => exact .inl (congrArg Except.error (exhaustion input h))
  | ok pair =>
    obtain ⟨stop,last⟩ := pair
    rw [c.entry.valid.abi.width] at h
    have done := Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) h
    obtain ⟨v,slots,source,_,rfl,out⟩ := (c.entry.serial policy).given_backward (c.closed.serial policy) rfl input.fits input.1 done
    exact .inr ⟨v,slots,last,rfl,Lexical.SmallStep.returns_iff.mpr source,out⟩

theorem budgets :
    Lexical.SmallStep.Diverges (p.serial policy denials) name xs mem ↔
      ∀ budget, Machine.exec g policy budget (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem = .error diagnostic := by
  rw [Lexical.SmallStep.Ready.diverges_iff (Lexical.SmallStep.ready c input),complete_local c input]
  constructor
  · intro never fuel
    cases h : Machine.exec g policy fuel (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem with
    | error m => exact congrArg Except.error (exhaustion input h)
    | ok pair =>
      obtain ⟨stop,last⟩ := pair
      exact (never ⟨stop,last,(),Provider.Execution.of_exec h⟩).elim
  · rintro every ⟨_,_,_,done⟩
    obtain ⟨fuel,success⟩ := done.closed.2
    change Machine.exec g policy fuel (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem = _ at success
    rw [every fuel] at success
    cases success

end ViveProofs.Expressions.Progress
