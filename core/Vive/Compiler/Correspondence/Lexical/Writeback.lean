-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Fresh
import Vive.Compiler.Correspondence.Lexical.Responses
import Vive.Compiler.Correspondence.Lexical.Vacancies
import Vive.Compiler.Correspondence.Lexical.Restoration

/-! Reconstruct the physical preparations for one ordered lexical call.
    After the call only the caller's unpassed places and all
    result places are required. Repeated input places are permitted. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

theorem restored {saved returned : Slots} (inside : i < saved.size) (once : outs.Nodup) (seen : i ∈ outs) :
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

private def cell : Option Nat → Cell
  | none => .vacant
  | some i => .word (.input i)

private theorem cell_ok {value : Option Packet} {v : Valuation} {ret : Slots} {j : Nat} (ok : Encoding.restored pos (value.getD []) ret[j]?) :
    (cell pos).holds (v.next value) (some ret[j]!) := by
  cases pos with
  | none =>
    change ret[j]? = some none at ok
    simp [cell,Cell.holds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,ok]
  | some k =>
    obtain ⟨x,reply,actual⟩ := ok
    obtain ⟨fit,eq⟩ := List.getElem?_eq_some_iff.mp reply
    simp [cell,Cell.holds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,actual,
      Term.eval,Valuation.next,Valuation.prepend,Inputs.prepend,fit,eq]

def State.reply (s : State) (ins outs : List Nat) (mode : Option Row) (code : Encoding := .packet)
    (carried : Nat → Option Nat := fun _ => none) : State :=
  let row := mode.getD []
  let k := row.length
  let bank := Bank.ofFn s.bank.cells.size fun i =>
    if i ∈ outs then cell (code.position (code.status mode) ins.length (ins.length+outs.idxOf i))
    else if i ∈ ins then
      match carried i with
      | some j => .word (.input j)
      | none => (s.bank i).passed.shift k
    else (s.bank i).shift k
  ⟨replyFacts s mode,bank,s.sizes.shift k⟩

private theorem State.Valid.remeasure (h : State.Valid s v slots width) (mode : fitsReply r value) :
    (s.reply ins outs r code carried).sizes.valid (v.next value) := by
  simpa only [State.reply,Valuation.next,←Row.size mode.holds] using Measures.shift_valid (ws := value.getD []) h.measured

theorem State.Valid.receive (h : State.Valid s v slots width) (mode : fitsReply r value) :
    (s.reply [] [] r).Valid (v.next value) slots width := by
  refine ⟨replyFacts_holds mode h,?_,h.size,h.remeasure mode⟩
  apply Bank.ofFn_holds
  intro i
  simpa [←Row.size mode.holds,Valuation.next,Valuation.prepend] using Cell.shift_holds (ws := value.getD []) (h.bank i)

theorem State.Valid.reply {value : Option Packet} {returned : Slots} (h : State.Valid s v slots width) (fresh : vacant slots outs) (once : outs.Nodup)
    (kept : keptViews slots (writeback slots ins outs returned)) (code : Encoding)
    (out : ∀ j < outs.length, Encoding.restored (code.position (code.status r) ins.length (ins.length+j)) (value.getD []) returned[ins.length+j]?)
    (arg : ∀ {i j}, carried i = some j → Encoding.restored (some j) (value.getD []) (writeback slots ins outs returned)[i]?)
    (mode : fitsReply r value) :
    (s.reply ins outs r code carried).Valid (v.next value) (writeback slots ins outs returned) width := by
  have count := Row.size mode.holds
  refine ⟨?_,?_,by simpa [writeback,moveArgs_size,restoreArgs_size] using h.size,h.remeasure mode⟩
  · exact replyFacts_holds mode h
  · apply Bank.ofFn_holds
    intro i
    simp only [State.reply,←count,mode.flag]
    by_cases hit : i ∈ outs
    · have inside := (Array.getElem?_eq_some_iff.mp (fresh i hit)).1
      rw [if_pos hit,writeback,restored (by simpa [moveArgs_size]) once hit]
      exact cell_ok (out _ (List.idxOf_lt_length hit))
    simp only [if_neg hit]
    by_cases input : i ∈ ins
    · rw [if_pos input]
      cases known : carried i with
      | none => exact Cell.shift_holds (ws := value.getD []) (Cell.passed_ok (h.bank i) kept)
      | some j =>
        obtain ⟨w,word,found⟩ := arg known
        obtain ⟨fit,eq⟩ := List.getElem?_eq_some_iff.mp word
        simp [found,Cell.holds,Term.eval,Valuation.next,Valuation.prepend,Inputs.prepend,fit,eq]
    rw [if_neg input,writeback,Range.call_other _ _ _ _ (by simp [input,hit])]
    exact Cell.shift_holds (h.bank i)

end Vive.Compiler.Correspondence.Lexical
