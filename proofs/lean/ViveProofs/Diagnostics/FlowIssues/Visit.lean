-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Walk
import ViveProofs.Diagnostics.FlowIssues.Emission

/-! Each rejected visit has one structured cause at its current input and prior state. -/
namespace ViveProofs.Diagnostics.FlowIssues
open Vive.Core

open Check Check.Flow
open Vive.Analysis.Worklist (Front)

abbrev Visit (α : Type) := Front Edge (Tables α)

private theorem join_iff : enter c pc old incoming = .error msg ↔
    ∃ prior reason, old = some prior ∧ joinLive c.slots prior incoming.live = .error reason ∧
      msg = display c.scope.decl pc (.join (joinError c prior incoming.live reason)) := by
  unfold enter
  cases old with
  | none => simp [pure,Except.pure]
  | some old =>
    cases h : joinLive c.slots old incoming.live with
    | error e => simp [annotated,h,Except.mapError,bind,Except.bind,display,Cause.text,eq_comm]
    | ok state => cases state <;> simp [annotated,h,Except.mapError,bind,Except.bind,pure,Except.pure]

private theorem step (c : Config) (pc : Nat) (input : Payload) (rest : List Edge) (seen : Array (Option Live))
    (summary : Summary α) (results : Array (Option α)) :
    visit c summary (pc,input) rest (seen,results) = .error msg ↔ enter c pc seen[pc]! input = .error msg ∨
      ∃ state, enter c pc seen[pc]! input = .ok (some state) ∧ emit c pc (promote c c.code[pc]! state) [] = .error msg := by
  unfold visit Vive.Analysis.Worklist.Ordered.visit expand
  cases h : enter c pc seen[pc]! input with
  | error e => simp [h,bind,Except.bind]
  | ok state =>
    cases state with
    | none => simp [h,bind,Except.bind,pure,Except.pure]
    | some v =>
      cases run : emit c pc (promote c c.code[pc]! v) [] <;>
        simp [h,run,bind,Except.bind,pure,Except.pure]

/-- The joined state may disagree with an earlier incoming edge.
    Otherwise the instruction checks its operands and emits its
    continuations using the promoted state. -/
inductive Problem (c : Config) (pc : Nat) (old : Option Live) (input : Payload) : Cause → Prop
  | join (stored : old = some prior) (run : joinLive c.slots prior input.live = .error reason) :
      Problem c pc old input (.join (joinError c prior input.live reason))
  | instruction (joined : enter c pc old input = .ok (some state))
      (fails : emission c pc (promote c c.code[pc]! state) = .error cause) : Problem c pc old input cause

def Problem.at_ (c : Config) (v : Visit α) := Problem c v.input.1 v.state.1[v.input.1]! v.input.2

theorem visit_iff (c : Config) (summary : Summary α) (v : Visit α) :
    visit c summary v.input v.rest v.state = .error msg ↔
      ∃ cause, Problem.at_ c v cause ∧ msg = display c.scope.decl v.input.1 cause := by
  obtain ⟨⟨pc,input⟩,rest,seen,results⟩ := v
  rw [step,join_iff]
  simp only [emission_iff,Problem.at_]
  constructor
  · rintro (⟨_,_,val,h,txt⟩|⟨_,ok,_,bad,txt⟩)
    · exact ⟨_,.join val h,txt⟩
    · exact ⟨_,.instruction ok bad,txt⟩
  · rintro ⟨why,reason,text⟩
    cases reason with
    | join val h => exact .inl ⟨_,_,val,h,text⟩
    | instruction ok bad => exact .inr ⟨_,ok,_,bad,text⟩

theorem Problem.unique (x : Problem c pc old input a) (y : Problem c pc old input b) : a = b := by
  cases x with
  | join value failed =>
    cases y with
    | join other bad =>
      cases Option.some.inj (value.symm.trans other)
      cases Except.error.inj (failed.symm.trans bad)
      rfl
    | instruction first _ =>
      have issue := (join_iff (c := c) (pc := pc) (incoming := input)).mpr ⟨_,_,value,failed,rfl⟩
      rw [issue] at first
      contradiction
  | instruction ok failed =>
    cases y with
    | join other bad =>
      have issue := (join_iff (c := c) (pc := pc) (incoming := input)).mpr ⟨_,_,other,bad,rfl⟩
      rw [issue] at ok
      contradiction
    | instruction first later =>
      cases Option.some.inj (Except.ok.inj (ok.symm.trans first))
      exact Except.error.inj (failed.symm.trans later)

end ViveProofs.Diagnostics.FlowIssues
