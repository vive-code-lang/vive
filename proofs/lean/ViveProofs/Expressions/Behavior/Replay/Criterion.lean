-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Replay.Blocked

/-! The replacement criterion for a recorded observation.
    Results, faults, requests and divergence need exactly the
    recorded receipts. Blocking also requires that any final
    prepared call remain unanswered. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

namespace Replay
variable {o u : Provider.Oracle σ} {ports : Interface α} {w z : World σ}

def StillBlocked (trace : Observation α σ → Prop) (o : Provider.Oracle σ) (log : Log σ) (z : World σ) : End α → Prop
  | .blocked => Unanswered trace o log z
  | _ => True

def Supports (trace : Observation α σ → Prop) (o : Provider.Oracle σ) : Observation α σ → Prop
  | .at_ log e z => Offers o log ∧ StillBlocked trace o log z e
  | .forever tape => History.Offered o tape

theorem offered (h : reference g policy o q ports w (.at_ log e z)) : Offers o log := by
  cases e with
  | result v =>
    obtain ⟨_,_,_,done_⟩ := h
    exact (ran done_).given offers_nil
  | fault msg =>
    have done_ := Provider.Interrupted.fault_iff.mp h
    exact (ran done_).given offers_nil
  | request =>
    obtain ⟨_,_,pre,_⟩ := asked.mp h
    exact (walked pre).given offers_nil
  | blocked =>
    obtain ⟨_,_,pre,_⟩ := waiting.mp h
    exact (walked pre).given offers_nil

private theorem finite_ (h : reference g policy o q ports w (.at_ log e z))
    (allow : Supports (reference g policy o q ports w) u (.at_ log e z)) :
    reference g policy u q ports w (.at_ log e z) := by
  have follow : Accepts o (logging u) log := supplies allow.1
  cases e with
  | result v =>
    obtain ⟨bit,xs,given,done_⟩ := h
    exact ⟨bit,xs,given,execution follow done_ List.prefix_rfl⟩
  | fault msg =>
    exact Provider.Interrupted.fault_iff.mpr (execution follow (Provider.Interrupted.fault_iff.mp h) List.prefix_rfl)
  | request =>
    obtain ⟨f,ks,pre,here⟩ := asked.mp h
    exact asked.mpr ⟨f,ks,path follow pre List.prefix_rfl,here⟩
  | blocked => exact stays h allow.1 allow.2

theorem reproduces (run : reference g policy o q ports w obs) :
    reference g policy u q ports w obs ↔ Supports (reference g policy o q ports w) u obs := by
  cases obs with
  | forever tape => exact History.Process.replace run
  | at_ log e z =>
    refine ⟨fun accept => ⟨offered accept,?_⟩,finite_ run⟩
    cases e with
    | blocked => exact closed accept
    | result | fault | request => exact True.intro

end Replay

end ViveProofs.Expressions.Behavior
