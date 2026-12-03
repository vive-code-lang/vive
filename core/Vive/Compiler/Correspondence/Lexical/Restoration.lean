-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Wiring
import Vive.Core.RangeReference

/-! Recover a loaned descriptor at every place of the resumed caller.
    Repeated inputs use the last write to their shared destination. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

def writeback (slots : Slots) (ins outs : List Nat) (returned : Slots) : Slots :=
  let actuals := ins ++ outs
  restoreArgs (moveArgs slots actuals) actuals returned

def keptViews (before after_ : Slots) :=
  ∀ (i : Nat) (v : Borrow), before[i]? = some (some v.encode) → after_[i]? = some (some v.encode)

private theorem descriptor {x : Borrowed.Actual} {b : Borrow} (eq : x.encode = b.encode) : x = .view b := by
  rcases x with w|(xs|v) <;> cases b <;> cases eq <;> rfl

private theorem argument {i k : Nat} {b : Borrow} {ins : List Nat} (read : gather slots ins = wires xs)
    (index : ins[k]? = some i) (h : slots[i]? = some (some b.encode)) : xs[k]? = some (.view b) := by
  have at_ := congrArg (fun (as : List (Option Value)) => as[k]?) read
  have live : slots[i]! = some b.encode := by simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h]
  simp only [gather,wires,List.getElem?_map,index,Option.map_some,live] at at_
  obtain ⟨item,v,eq⟩ := Option.map_eq_some'.mp at_.symm
  rw [descriptor (Option.some.inj (eq.trans live))] at v
  exact v

private theorem last {ins : List Nat} (h : i ∈ ins) : ∃ front after_, ins = front++i::after_ ∧ i ∉ after_ := by
  induction ins with
  | nil => cases h
  | cons k ks ih =>
    by_cases hit : i ∈ ks
    · obtain ⟨before,after_,rfl,more⟩ := ih hit
      exact ⟨k::before,after_,rfl,more⟩
    · obtain rfl := (List.mem_cons.mp h).resolve_right hit
      exact ⟨[],ks,rfl,hit⟩

theorem keptViews.writeback (ready : gather slots ins = wires xs) (fresh : vacant slots outs)
    (saved : Borrowed.returned xs ret) : keptViews slots (Lexical.writeback slots ins outs ret) := by
  intro i b h
  have bound := (Array.getElem?_eq_some_iff.mp h).1
  have apart : i ∉ outs := by
    intro hit
    have e := fresh i hit
    rw [h] at e
    cases e
  by_cases seen : i ∈ ins
  · obtain ⟨left,right,rfl,none⟩ := last seen
    have val := saved left.length b (argument ready (by simp) h)
    simp only [Nat.zero_add] at val
    unfold Lexical.writeback
    simp only [List.append_assoc,List.cons_append]
    rw [Range.restore_last_actual _ _ _ _ _ (by simpa [moveArgs_size]) (by simp [none,apart])]
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,val]
  · rw [Lexical.writeback,Range.call_other _ _ _ _ (by simp [seen,apart]),h]

end Vive.Compiler.Correspondence.Lexical
