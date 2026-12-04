-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Values

/-! A complete frame supplies the refined contents of each successful operand read. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

variable {g : Env}

structure State (g : Env) (slots : Slots) : Prop where
  values : Values g.records g.slots slots
  width : slots.size = g.slots.size

theorem State.read (valid : State g slots) (read : liveAt slots i = .ok v) : Valid g.records (g.ty i) v := by
  have got := slot_value read
  apply valid.values.get _ got
  rw [←valid.width]
  by_cases h : i < slots.size
  · exact h
  rw [getElem!_neg slots i h] at got
  contradiction

theorem Values.remove (is : List Nat) (h : Values g.records g.slots s) :
    Values g.records g.slots (is.foldl (fun state i => state.set! i none) s) := by
  induction is generalizing s with
  | nil => exact h
  | cons i _ ih => exact ih (h.clear i)

theorem Values.assign (pairs : List (Nat × Value)) (h : Values g.records g.slots s)
    (all : ∀ i v, (i,v) ∈ pairs → Valid g.records (g.ty i) v) :
    Values g.records g.slots (pairs.foldl (fun state p => state.set! p.1 (some p.2)) s) := by
  induction pairs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨i,v⟩ := x
    exact ih (h.put (all i v (.head _))) (fun a b m => all a b (.tail _ m))

theorem Values.outside (old : Values g.records g.slots s)
    (same : ∀ i, relevant g.records (g.ty i) → (after : Slots)[i]? = s[i]?) : Values g.records g.slots after := by
  intro i slot hit v got
  by_cases keep : relevant g.records slot.ty
  · rw [CallInventory.value_eq_join,same i (by simpa [Env.ty,Env.slot,hit] using keep),←CallInventory.value_eq_join] at got
    exact old i slot hit v got
  exact Valid.plain (Bool.eq_false_iff.mpr keep)

end ViveProofs.Execution.Domains
