-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Fresh
import Vive.Compiler.Correspondence.Lexical.Vacancies
import Vive.Core.RangeReference

/-! Reconstruct the physical preparations for one ordered lexical call.
    After the call only the caller's unpassed places and all
    result places are required. Repeated input places are permitted. -/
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

private theorem gather_vacant (vac : vacant slots outs) :
    gather slots outs = List.replicate outs.length none := by
  induction outs with
  | nil => rfl
  | cons i tail ih =>
    have head := vac i (by simp)
    have rest := ih (fun j hj => vac j (by simp [hj]))
    simp [gather,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,head,List.replicate_succ] at *
    exact rest

theorem preflight (terms : gather slots ins = encoded v args) (vac : vacant slots outs) :
    prepareCall slots (ins ++ outs) [] = .ok (some (callArgs (args.map (Term.eval v)) outs.length,[])) := by
  change Except.ok (some ((gather slots (ins ++ outs)).toArray,[])) = _
  rw [show gather slots (ins++outs) = gather slots ins ++ gather slots outs from List.map_append,terms,gather_vacant vac]
  simp [callArgs,encoded,Function.comp_def]

def writeback (slots : Slots) (ins outs : List Nat) (returned : Slots) : Slots :=
  let actuals := ins ++ outs
  restoreArgs (moveArgs slots actuals) actuals returned

private theorem restored (inside : i < saved.size) (once : outs.Nodup) (seen : i ∈ outs) :
    (restoreArgs saved (ins++outs) returned)[i]? = some returned[ins.length+outs.idxOf i]! := by
  induction outs generalizing ins with
  | nil => cases seen
  | cons j js ih =>
    obtain ⟨h,ok⟩ := List.nodup_cons.mp once
    by_cases eq : j = i
    · subst j
      simpa using Range.restore_last_actual saved returned ins js i inside h
    · have mem : i ∈ js := (List.mem_cons.mp seen).resolve_left (Ne.symm eq)
      have r := ih (ins := ins++[j]) ok mem
      simpa [List.idxOf_cons,show (j == i) = false by simp [eq],Nat.add_assoc,Nat.add_comm 1 (js.idxOf i)] using r

private theorem result_at (fresh : vacant slots outs) (once : outs.Nodup) (seen : i ∈ outs)
    (out : emitted ins.length outs.length value returned) :
    (writeback slots ins outs returned)[i]? = some (((value.getD [])[outs.idxOf i]?).map Value.word) := by
  have inside := (Array.getElem?_eq_some_iff.mp (fresh i seen)).1
  have idx : outs.idxOf i < outs.length := List.idxOf_lt_length seen
  rw [writeback,restored (by simpa [moveArgs_size]) once seen]
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,out.2 _ idx]

def Shape.options (s : Shape) : List (Option Row) := none :: s.rows.map some

def fitsReply : Option Row → Option Packet → Prop
  | none,none => True
  | some r,some ws => r.holds ws
  | _,_ => False

theorem published.reply (out : published i d value slots) : ∃ r ∈ d.options, fitsReply r value := by
  cases value with
  | none => exact ⟨none,by simp [Shape.options],True.intro⟩
  | some ws =>
    obtain ⟨r,hit,h⟩ := out.2 ws rfl
    exact ⟨some r,by simp [Shape.options,hit],h⟩

theorem fitsReply.width (h : fitsReply r v) : r.map List.length = v.map List.length := by
  cases r <;> cases v <;> first | rfl | exact congrArg some (Row.size h).symm | cases h

theorem fitsReply.flag (h : fitsReply r v) : r.isSome = v.isSome := by
  cases r <;> cases v <;> first | rfl | cases h

def State.reply (s : State) (ins outs : List Nat) (mode : Option Row) : State :=
  let row := mode.getD []
  let k := row.length
  let bank := Bank.ofFn s.bank.cells.size fun i =>
    if i ∈ outs then if mode.isSome then Cell.word (.input (outs.idxOf i)) else .vacant
    else if i ∈ ins then .unknown else (s.bank i).shift k
  let facts := Facts.empty.includeAll (s.facts.rules.map (Test.shift k))
  ⟨facts.includeAll (row.tests (.fresh k)),bank⟩

theorem State.Valid.reply (h : State.Valid s v slots width) (fresh : vacant slots outs) (once : outs.Nodup)
    (out : emitted ins.length outs.length value returned) (mode : fitsReply r value) :
    (s.reply ins outs r).Valid (v.next value) (writeback slots ins outs returned) width := by
  have bound : Row.holds (r.getD []) (value.getD []) := by
    cases value <;> cases r <;> first | exact mode | cases mode
  have count := Row.size bound
  refine ⟨?_,?_,by simpa [writeback,moveArgs_size,restoreArgs_size] using h.size⟩
  · apply Facts.includes
    · apply Facts.includes Facts.empty_valid
      simpa only [Inputs.next,←count] using Facts.shift (ws := value.getD []) h.facts
    · apply Row.assume
      simpa only [Inputs.next,←count,Terms.eval_fresh] using bound
  · apply Bank.ofFn_holds
    intro i
    simp only [State.reply,←count,mode.flag]
    by_cases hit : i ∈ outs
    · rw [if_pos hit,result_at fresh once hit out]
      cases value with
      | none => simp [Cell.holds]
      | some ws =>
        have size := out.1 ws rfl
        have idx : outs.idxOf i < ws.length := by rw [size]; exact List.idxOf_lt_length hit
        simp [Cell.holds,Term.eval,Inputs.next,Inputs.prepend,idx]
    simp only [if_neg hit]
    by_cases arg : i ∈ ins
    · simp [arg,Cell.holds]
    rw [if_neg arg,writeback,Range.call_other _ _ _ _ (by simp [arg,hit])]
    exact Cell.shift_holds (h.bank i)

end Vive.Compiler.Correspondence.Lexical
