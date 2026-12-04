-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Requests.Alignment

/-! A resource activation can finish its preceding calls, descend
    through a retained helper, and reach a query in an opaque
    supplier. A direct native request is visible before a reply.
    A supplied local helper exposes its reached native requests. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Requests
open Reference Lexical.Owned.Exact
open Lexical.SmallStep (raisedAt)
open Lexical.SmallStep.Requested (Watcher native Pending)
open ViveProofs.Divergence (Configuration Continues Segment)

open Interactions (Body)
variable {o : Provider.Oracle σ} {w : Watcher σ}

inductive MayAsk (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (w : Watcher σ)
    (name : String) (xs : Slots) (m : Memory) (h : σ) : Prop where
  | native (found : Machine.findProc g name = .ok q) (leaf : q.decl.nativeLeaf = some fn)
      (accepted : w fn xs (m,h))
  | worker (found : Machine.findProc g name = .ok q) (local_ : q.decl.nativeLeaf = none)
      (seen : Pending g policy o w q xs m h)

def supplied (p : Body) (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) :=
  replies p.contracts (Lexical.Owned.External g policy o)

def Asking (p : Body) (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (w : Watcher σ) (a : Paths.Focus σ) :=
  ∃ events b, Paths.Walk (Paths.Move p (supplied p g policy o)) a events b ∧ Paths.Outside p (MayAsk g policy o w) b

theorem Asking.step (go : Paths.Move p (supplied p g policy o) a e b) (h : Asking p g policy o w b) :
    Asking p g policy o w a := by
  obtain ⟨events,b,walk,hit⟩ := h
  exact ⟨_,b,.cons go walk,hit⟩

private theorem pair (keys : Covers g g') (h : MayAsk g policy o w n xs m k) : MayAsk g' policy o w n xs m k := by
  cases h with
  | native found leaf h =>
    obtain ⟨b,hit,id_,_⟩ := keys (by simpa using Provider.resolved found)
    exact .native (by simp only [Machine.findProc,hit]) (id_.symm.trans leaf) h
  | worker found local_ seen =>
    have origin : g.findProc? n = some _ := (Checked.findProc?_eq ..).trans (Provider.resolved found)
    obtain ⟨b,hit,id_,⟨cert⟩⟩ := keys origin
    exact .worker (by simp only [Machine.findProc,hit]) (id_.symm.trans local_) (aligned cert origin hit local_ seen)

private theorem same (pair_ : Coupled g g') : MayAsk g policy o w = MayAsk g' policy o w := by
  funext n xs m h
  exact propext ⟨pair pair_.1,pair pair_.2⟩

theorem coupled (pair_ : Coupled g g') : Asking p g policy o w a ↔ Asking p g' policy o w a := by
  unfold Asking supplied
  rw [pair_.agrees _ policy o,same pair_]

end Requests

end ViveProofs.Expressions.Resources
