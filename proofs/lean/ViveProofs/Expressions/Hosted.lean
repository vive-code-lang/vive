-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Clients
import Vive.Compiler.Correspondence.Lexical.Hosted.Occupancy
import Vive.Compiler.Correspondence.Lexical.Hosted.Driver
import Vive.Core.Reference.Provider.Log

/-! From the original client and provider documents, compare executions
    under the same native host. The checked leaf consumes the declared
    word frame. The theorem includes any state or observation history
    accumulated by the host, on both ordinary return and refusal. -/
namespace ViveProofs.Expressions.Views
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical (Packet HostFrame)
open Lexical.Borrowed (Program Actuals)

def Receives (s : Result Lexical.Borrowed.Program) (name : String) (args : Actuals) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (before : Memory × σ) (v : Option Packet) (after_ : Memory × σ) :=
  ∃ p, s = .ok p ∧ ((p.serial policy).on (.host true oracle)).produces name args before v after_

def Runs (s : Result Checked) (target : String) (args : Actuals) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (before : Memory × σ) (v : Option Packet) (after_ : Memory × σ) :=
  ∃ input graph names q, s = .ok input ∧ input.prepareRoots target = .ok (graph,names) ∧
    graph.findProc? target = some q ∧ Lexical.Borrowed.executes graph q policy oracle args before v after_

theorem Translation.hosted_iff {α : Type} {meaning : α → Lexical.Borrowed.Program} {src : Result α} (c : Translation meaning src compiled root target true) (valid : Lexical.HostFrame.conforms c.graph oracle) :
    Receives (src.map meaning) root args policy oracle a v z ↔ Runs compiled target args policy oracle a v z := by
  have found := c.lexical.selected
  simp at found
  simp [Receives,Runs,c.original,c.built,c.selected,found]
  exact c.lexical.hosted_iff valid

end ViveProofs.Expressions.Views

namespace ViveProofs.Expressions.Clients
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical (Packet HostFrame)
open Lexical.Borrowed (Program Actuals)

def receives {σ : Type} (s : Supplied.Snapshot) := @Views.Receives σ (program s)
def runs {σ : Type} (s : Supplied.Snapshot) := @Views.Runs σ (compiled s)

theorem hosted_iff (c : Certificate s name target true) (valid : HostFrame.conforms c.graph oracle) :
    receives s name args policy oracle a v z ↔ runs s target args policy oracle a v z :=
  Views.Translation.hosted_iff c valid

theorem recorded_iff {oracle : Provider.Oracle σ} (c : Certificate s name target true) (valid : HostFrame.conforms c.graph oracle)
    (observe : Provider.Observer σ α) :
    receives s name args policy (Provider.recording oracle observe) (mem,first,log) v (final,last,events) ↔
    runs s target args policy (Provider.recording oracle observe) (mem,first,log) v (final,last,events) := by
  apply hosted_iff c
  intro n f key ws m a ret z size hit
  exact valid key size hit.1

/-- Execute the source computation with a concrete host function. -/
def evaluated (s : Supplied.Snapshot) (name : String) (args : Actuals) (policy : RunPolicy) (call : HostFrame.ProviderFn σ)
    (before : Memory × σ) (v : Option Packet) (after_ : Memory × σ) :=
  ∃ p, program s = .ok p ∧ ∃ n log,
    ((p.serial policy).on (.host true (HostFrame.oracle call))).evaluate n name args before = some (log,v,after_)

/-- Run the actual selected worker to completion through the ordinary
    provider replay driver. Both the result slots and the entire
    resulting state are observed. -/
def replayed (s : Supplied.Snapshot) (target : String) (args : Actuals) (policy : RunPolicy) (call : HostFrame.ProviderFn σ)
    (before : Memory × σ) (v : Option Packet) (after_ : Memory × σ) :=
  ∃ input graph names q, compiled s = .ok input ∧ input.prepareRoots target = .ok (graph,names) ∧
    graph.findProc? target = some q ∧ Lexical.Borrowed.aligned q args ∧ ∃ slots,
      (∃ n, ((HostFrame.driver call).run graph policy n (Lexical.Borrowed.start q args (Lexical.resultWidth q)) []
        before.1 before.2).map Subtype.val = .ok (.returned v.isSome slots,after_.1,after_.2)) ∧
      Lexical.emitted args.length (Lexical.resultWidth q) v slots ∧ Lexical.Borrowed.returned args slots

theorem replay_iff (c : Certificate s name target true) (valid : HostFrame.conforms c.graph (HostFrame.oracle call)) :
    evaluated s name args policy call a v z ↔ replayed s target args policy call a v z := by
  have run := hosted_iff c valid (args := args) (policy := policy) (a := a) (v := v) (z := z)
  simpa only [receives,Views.Receives,Views.Runs,Lexical.Borrowed.Program.evaluate_iff,runs,Lexical.Borrowed.executes,HostFrame.run_iff,evaluated,replayed] using run

end ViveProofs.Expressions.Clients
