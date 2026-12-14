-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Clone
import ViveProofs.CoreSyntax.Call.Binding

/-! The concrete call reconstructed from a checked instruction carries
    every positional operand across specialization. Optional byte
    windows apply to their declared argument positions. -/
namespace ViveProofs.CoreSyntax.Call
open Vive.Core
open Vive.Source (Invocation Instruction)
open KeyLower (reifyCall)

def bound (slot : Nat → String) : Arg → String
  | .reg i => slot i
  | .lit v => toString v

inductive Actual (slot : Nat → String) (pos i : Nat) (windows : List CallWindow) : String → Prop
  | place (full : ∀ w ∈ windows, w.position ≠ pos) : Actual slot pos i windows (slot i)
  | window (chosen : w.position = pos) (first : windows = before ++ w :: rest)
      (earlier : ∀ v ∈ before, v.position ≠ pos) :
      Actual slot pos i windows s!"{slot i}[{bound slot w.start},{bound slot w.count}]"

structure Actuals (slot : Nat → String) (positions : List Nat) (windows : List CallWindow)
    (names : List String) : Prop where
  length : names.length = positions.length
  atIndex : ∀ index (h : index < names.length),
    Actual slot index (positions[index]'(length ▸ h)) windows names[index]

theorem reified (slot target positions windows grants edge) :
    ∃ names, Actuals slot positions windows names ∧
      reifyCall slot target positions windows grants edge = ⟨target,⟨some names,grants⟩,edge⟩ := by
  let names := (reifyCall slot target positions windows grants edge).binding.operands.getD []
  refine ⟨names,⟨?_,?_⟩,rfl⟩
  · simp [names,reifyCall]
  · intro index h
    simp only [names,reifyCall,Option.getD,List.getElem_mapIdx]
    cases range : windows.find? (·.position == index) with
    | none => exact .place (by simpa [List.find?_eq_none] using range)
    | some w =>
      simp only [List.find?_eq_some_iff_append, beq_iff_eq, Bool.not_eq_true'] at range
      obtain ⟨chosen,_,_,split,earlier⟩ := range
      exact .window chosen split (by simpa using earlier)

/-- The production call reader recovers the target, edge, grants and exact
    ordered operand list on recheck, independently of any keywords in
    slot names. Actual-slot and window resolution still follow this step. -/
theorem recheck_call (slot target positions windows grants edge locals) :
    ∃ inv names, (Instruction.invoke (reifyCall slot target positions windows grants edge)).call? = .ok (some inv) ∧
      inv.target = target ∧ inv.edge = edge ∧ inv.binding.grants = grants ∧
      inv.binding.bind target locals positions.length = .ok names ∧
      Actuals slot positions windows names := by
  obtain ⟨names,order,eq⟩ := reified slot target positions windows grants edge
  rw [eq]
  exact ⟨_,names,rfl,rfl,rfl,rfl,bind_iff.mpr ⟨order.length,.inl rfl⟩,order⟩

private theorem Actual.complete (h : Actual slot pos index [] name) : name = slot index := by
  cases h with
  | place => rfl
  | window _ eq _ => simp at eq

theorem recheck_places (slot target positions grants edge locals) :
    (reifyCall slot target positions [] grants edge).binding.bind target locals positions.length =
      .ok (positions.map slot) := by
  obtain ⟨names,actuals,eq⟩ := reified slot target positions [] grants edge
  rw [eq]
  refine bind_iff.mpr ⟨by simp, .inl ?_⟩
  have same : names = positions.map slot := by
    apply List.ext_getElem (by simpa using actuals.length)
    intro i h _
    rw [List.getElem_map]
    exact (actuals.atIndex i h).complete
  exact congrArg some same

end ViveProofs.CoreSyntax.Call
