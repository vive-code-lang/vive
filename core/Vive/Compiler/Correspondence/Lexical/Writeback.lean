-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Fresh
import Vive.Compiler.Correspondence.Lexical.Vacancies
import Vive.Core.RangeReference

/-! Reconstruct the physical preparations for one ordered lexical call.
    After the call only the caller's unpassed places and the last,
    result place are required. Repeated input places are permitted. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

abbrev gather (slots : Slots) (args : List Nat) := args.map fun i => slots[i]!
abbrev encoded (v : Inputs) (args : List Term) := args.map fun t => some (Value.word (t.eval v))

def State.gathers (s : State) (inputs : List Nat) (values : List Term) :=
  ∀ {v slots width}, s.Valid v slots width → gather slots inputs = encoded v values

def State.preflight (s : State) : (inputs : List Nat) → (values : List Term) →
    Result (PLift (s.gathers inputs values))
  | [], [] => .ok ⟨fun _ => rfl⟩
  | i::is,x::xs => do
    let ⟨t,at_⟩ ← s.bank.operand (.reg i)
    let eq ← s.same t x
    let tail ← s.preflight is xs
    return ⟨fun {v} {slots} _ h => by
      have item : slots[i]? = some (some (.word (x.eval v))) := by
        rw [←eq.down v h.facts]
        exact Bank.value h.bank at_
      change slots[i]! :: gather slots is = some (.word (x.eval v)) :: encoded v xs
      rw [tail.down h]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,item]⟩
  | _,_ => .error "call input arity differs"

theorem preflight (terms : gather slots ins = encoded v args) (vac : slots[dst]? = some none) :
    prepareCall slots (ins ++ [dst]) [] = .ok (some (callArgs (args.map (Term.eval v)),[])) := by
  change Except.ok (some ((gather slots (ins ++ [dst])).toArray,[])) = _
  simp only [gather,List.map_append,List.map_cons,List.map_nil]
  rw [show (ins.map _) = _ from terms]
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,vac,callArgs,encoded,Function.comp_def]

def writeback (slots : Slots) (ins : List Nat) (dst : Nat) (returned : Slots) : Slots :=
  let actuals := ins ++ [dst]
  restoreArgs (moveArgs slots actuals) actuals returned

def State.reply (s : State) (ins : List Nat) (dst : Nat) (d : Domain) (ok : Bool) : State :=
  let bounds := if ok then d.tests (.input 0) else []
  let bank := fun i =>
    if i = dst then if ok then Cell.word (.input 0) else .vacant
    else if i ∈ ins then .unknown else (s.bank i).shift
  ⟨bounds ++ s.facts.map Test.shift,bank⟩

private theorem result_at (inside : dst < slots.size) (out : produced ins.length d value returned) :
    (writeback slots ins dst returned)[dst]? = some (value.map Value.word) := by
  unfold writeback
  rw [Range.restore_last_actual _ _ _ _ _ (by simpa [moveArgs_size]) (by simp)]
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,out.1]

theorem State.Valid.reply (h : State.Valid s v slots width) (inside : dst < slots.size)
    (out : produced ins.length d value returned) :
    (s.reply ins dst d value.isSome).Valid (v.next value) (writeback slots ins dst returned) width := by
  refine ⟨?_,?_,by simpa [writeback,moveArgs_size,restoreArgs_size] using h.size⟩
  · intro p hp
    rcases List.mem_append.mp hp with bound|prior
    · cases value with
      | none => cases bound
      | some w => exact (Domain.tests_iff ..).mpr (out.2 w rfl) p bound
    · exact Facts.shift h.facts p prior
  · intro i
    dsimp [State.reply]
    by_cases hit : i = dst
    · subst i
      rw [if_pos rfl,result_at inside out]
      cases value <;> rfl
    simp only [if_neg hit]
    by_cases arg : i ∈ ins
    · simp [arg,Cell.holds]
    rw [if_neg arg,writeback,Range.call_other _ _ _ _ (by simp [arg,hit])]
    exact Cell.shift_holds (h.bank i)

end Vive.Compiler.Correspondence.Lexical
