-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Execution
import Vive.Compiler.Correspondence.Lexical.SmallStep.Interruption
import Vive.Core.Reference.Provider.Log

/-! A prefix of the lexical source can issue a specified native
    request precisely when a prefix of the deployed Reference
    invocation can issue it. The coupling observes the exact
    prepared arguments and world before the operation. Its host
    state can record the preceding provider response history. -/
namespace ViveProofs.Expressions.Requests
open Vive.Core Reference Vive.Compiler.Correspondence

open Lexical (resultWidth)
open Lexical.Borrowed (Actuals callArgs)
open Lexical.SmallStep.Requested (Watcher intercept Pending prefix_iff)

def Awaited (source : Result Lexical.Borrowed.Program) (key : String) (xs : Actuals) (policy : RunPolicy)
    (enabled : Bool) (oracle : Provider.Oracle σ) (watch : Watcher σ) (mem : Memory) (state : σ) :=
  ∃ p, source = .ok p ∧ Lexical.SmallStep.Intent.seeks ((p.serial policy).on (.host enabled oracle))
    (intercept none watch) key xs (mem,state)

def Offered (built : Result Checked) (target : String) (xs : Actuals) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (watch : Watcher σ) (mem : Memory) (state : σ) :=
  ∃ input g names proc, built = .ok input ∧ input.prepareRoots target = .ok (g,names) ∧
    g.findProc? target = some proc ∧ Pending g policy oracle watch proc (callArgs xs (resultWidth proc)) mem state

variable {α : Type} {meaning : α → Lexical.Borrowed.Program} {src : Result α} {nominal enabled : Bool}
  {format : α → Lexical.Encoding} {oracle : Provider.Oracle σ}
  (c : Views.Translation meaning src built name target enabled nominal format)
  (valid : Execution.Accepted (src.map meaning) name xs nominal)
  (source : enabled → Lexical.HostFrame.conforms c.graph oracle)
include c valid source

theorem issued_iff : Awaited (src.map meaning) name xs policy enabled oracle watch mem h ↔
    Offered built target xs policy oracle watch mem h := by
  simp [-Checked.findProc?_eq,Awaited,Offered,c.original,c.built,c.selected,c.lexical.selected]
  exact prefix_iff c.lexical ((Execution.accepted_iff c).mp valid) source

def atRequest (key : NativeLeaf) (args : Slots) (m : Memory) (state : σ) (trace : List δ) : Watcher (σ × List δ) :=
  fun n actual w => n = key ∧ actual = args ∧ w = (m,state,trace)

theorem history_iff (event : Provider.Observer σ δ) :
    Awaited (src.map meaning) name xs policy enabled (Provider.recording oracle event)
      (atRequest key slots m st trace) mem (h,[]) ↔
    Offered built target xs policy (Provider.recording oracle event) (atRequest key slots m st trace) mem (h,[]) := by
  apply issued_iff c valid
  intro en n f selected args initial state out last size req
  exact source en selected size req.1

end ViveProofs.Expressions.Requests
