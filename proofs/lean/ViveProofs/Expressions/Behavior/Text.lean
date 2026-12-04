-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Values
import ViveProofs.Expressions.HostContracts

/-! Read the lexical declaration from the captured text. Its
    behavior is exactly the serial Reference behavior of the
    compiler-selected worker, under the declared input and
    provider contracts. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

namespace Values
open Lexical.Borrowed (Actuals)
def source (src : Result Lexical.Borrowed.Program) (name : String) (en : Bool) (policy : RunPolicy)
    (o : Provider.Oracle σ) (xs : Actuals) (w : World σ) (obs : Observation ResultValue σ) :=
  ∃ p, src = .ok p ∧ describes (p.serial policy) en none o name xs w obs

variable {o : Provider.Oracle σ} {w : World σ} {en nom : Bool} {α : Type}
    {meaning : α → Lexical.Borrowed.Program} {src : Result α} {fmt : α → Lexical.Encoding}

theorem compiled_iff (c : Views.Translation meaning src built name target en nom fmt)
    (input : Execution.Accepted (src.map meaning) name xs nom) (host : en → Lexical.HostFrame.conforms c.graph o) :
    source (src.map meaning) name en policy o xs w obs ↔ compiled built target (ports xs (fmt c.front)) policy o w obs := by
  rw [Behavior.selected c.built c.selected c.lexical.selected]
  simp only [source,c.original,Except.ok.injEq,exists_eq_left']
  exact selected c.lexical ((Execution.accepted_iff c).mp input) host

theorem hosted_iff {meaning : Clients.Sources → Lexical.Borrowed.Program} {fmt : Clients.Sources → Lexical.Encoding}
    (c : Views.Translation meaning read_ built name target true nom fmt)
    (declarations : HostContracts.Covers c.front c.graph) (input : Execution.Accepted (read_.map meaning) name xs nom)
    (supplied : HostContracts.Conforms read_ o) :
    source (read_.map meaning) name true policy o xs w obs ↔ compiled built target (ports xs (fmt c.front)) policy o w obs :=
  compiled_iff c input (fun _ => declarations.physical c.resolved supplied)

end Values

end ViveProofs.Expressions.Behavior
