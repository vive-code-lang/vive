-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Fresh
import Vive.Compiler.Correspondence.Lexical.Vacancies
import Vive.Compiler.Correspondence.Lexical.Restoration

/-! Reconstruct the physical preparations for one ordered lexical call.
    After the call only the caller's unpassed places and all
    result places are required. Repeated input places are permitted. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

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

def replyFacts (s : State) (mode : Option Row) :=
  let row := mode.getD []
  let k := row.length
  (Facts.empty.includeAll (s.facts.rules.map (Test.shift k))).includeAll (row.tests (.fresh k))

theorem fitsReply.holds (mode : fitsReply r value) : Row.holds (r.getD []) (value.getD []) := by
  cases value <;> cases r <;> first | exact mode | cases mode

private theorem replyFacts_holds (mode : fitsReply r value) (h : State.Valid s v slots width) :
    (replyFacts s r).holds (v.next value) := by
  have bound := mode.holds
  have count := Row.size bound
  apply Facts.includes
  · apply Facts.includes Facts.empty_valid
    simpa only [Valuation.next,Valuation.prepend,←count] using Facts.shift (ws := value.getD []) h.facts
  · apply Row.assume
    simpa only [Valuation.next,Valuation.prepend,←count,Terms.eval_fresh] using bound

private def Cell.passed : Cell → Cell
  | .borrow n k => .borrow n k
  | .piece name x y => .piece name x y
  | .slice name x y => .slice name x y
  | _ => .unknown

private theorem Cell.passed_ok {i : Nat} {c : Cell} (h : c.holds v slots[i]?) (keep : keptViews slots other) :
    c.passed.holds v other[i]? := by
  cases c <;> try exact True.intro
  · obtain ⟨d,eq,k,seen⟩ := h
    exact ⟨d,eq,k,keep i d seen⟩
  · obtain ⟨p,d,eq,k,seen⟩ := h
    exact ⟨p,d,eq,k,keep i (.words d) seen⟩
  · obtain ⟨p,d,eq,k,seen⟩ := h
    exact ⟨p,d,eq,k,keep i (.bytes d) seen⟩

def State.reply (s : State) (ins outs : List Nat) (mode : Option Row) : State :=
  let row := mode.getD []
  let k := row.length
  let bank := Bank.ofFn s.bank.cells.size fun i =>
    if i ∈ outs then if mode.isSome then Cell.word (.input (outs.idxOf i)) else .vacant
    else if i ∈ ins then (s.bank i).passed.shift k else (s.bank i).shift k
  ⟨replyFacts s mode,bank,s.sizes.shift k⟩

private theorem State.Valid.remeasure (h : State.Valid s v slots width) (mode : fitsReply r value) :
    (s.reply ins outs r).sizes.valid (v.next value) := by
  simpa only [State.reply,Valuation.next,←Row.size mode.holds] using Measures.shift_valid (ws := value.getD []) h.measured

theorem State.Valid.receive (h : State.Valid s v slots width) (mode : fitsReply r value) :
    (s.reply [] [] r).Valid (v.next value) slots width := by
  refine ⟨replyFacts_holds mode h,?_,h.size,h.remeasure mode⟩
  apply Bank.ofFn_holds
  intro i
  simpa [←Row.size mode.holds,Valuation.next,Valuation.prepend] using Cell.shift_holds (ws := value.getD []) (h.bank i)

theorem State.Valid.reply (h : State.Valid s v slots width) (fresh : vacant slots outs) (once : outs.Nodup)
    (kept : keptViews slots (writeback slots ins outs returned)) (out : emitted ins.length outs.length value returned) (mode : fitsReply r value) :
    (s.reply ins outs r).Valid (v.next value) (writeback slots ins outs returned) width := by
  have count := Row.size mode.holds
  refine ⟨?_,?_,by simpa [writeback,moveArgs_size,restoreArgs_size] using h.size,h.remeasure mode⟩
  · exact replyFacts_holds mode h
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
        simp [Cell.holds,Term.eval,Valuation.next,Valuation.prepend,Inputs.prepend,idx]
    simp only [if_neg hit]
    by_cases arg : i ∈ ins
    · rw [if_pos arg]; exact Cell.shift_holds (ws := value.getD []) (Cell.passed_ok (h.bank i) kept)
    rw [if_neg arg,writeback,Range.call_other _ _ _ _ (by simp [arg,hit])]
    exact Cell.shift_holds (h.bank i)

end Vive.Compiler.Correspondence.Lexical
