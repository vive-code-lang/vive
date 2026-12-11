-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Operands
import ViveProofs.CoreSyntax.StorageOp.Prepared.Literals
import Vive.Core.Check.Elaboration.CallStages

/-! Preparation of one call numbers source operands and materializes
    its discarded results, windows and temporary loans. An upgrade
    of a loan or a change of its roots keeps the original name. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core Check.Elaboration
open Result (bind_ok forIn_inv)

private theorem modified (h : Allocated b) (i : Nat) (f : Slot → Slot) (kept : ∀ s, (f s).name = s.name) :
    Allocated (b.modify i f kept) := by
  change Inventory (b.slots.modify i f).toList
  rw [Array.toList_modify]
  exact h.update f kept i

private theorem loan (elements : Bool) (j : Nat) : Spelling (if elements then s!"element loan {j}" else s!"octet loan {j}") := by
  split
  · right; reserved_word "element"
  · right; reserved_word "octet"

set_option maxHeartbeats 800000 in
theorem call (fields : FieldsNamed p.records) (start : Allocated b)
    (hit : prepareCall p scope methods d visible b site pc inv results = .ok out) :
    Allocated out := by
  unfold prepareCall at hit
  obtain ⟨spec,src,edge⟩ := inv
  obtain ⟨⟨key,spelled⟩,_,rest⟩ := Result.bind_ok hit
  obtain ⟨callee,_,rest⟩ := bind_ok rest
  obtain ⟨tokens,_,rest⟩ := bind_ok rest
  obtain ⟨⟨firstB,bounds⟩,first,rest⟩ := bind_ok rest
  have left : Allocated firstB := by
    apply bindNames_keeps first Allocated start
    exact fun prior used place => actual fields (literal prior used) place
  obtain ⟨ops,_,rest⟩ := bind_ok rest
  obtain ⟨types,_,rest⟩ := bind_ok rest
  obtain ⟨filled,second,rest⟩ := bind_ok rest
  simp only [materializeArgs,bind_pure] at second
  have inner : Allocated filled.builder := by
    apply forIn_inv second (fun st => Allocated st.builder) left
    rintro ⟨⟨operand,formal⟩,pos⟩ _ args _ prior ok
    dsimp only [CallArgs.push] at ok prior
    repeat' first
      | cases Except.ok.inj ok
        first
        | exact prior
        | exact modified prior _ _ _
        | simp only [Allocated]
          split
          · apply Inventory.push (Inventory.push prior (loan true _)); right; reserved_word "slice"
          · apply Inventory.push prior; right; reserved_word "slice"
        | apply Inventory.push prior
          first
          | exact loan _ _
          | right; reserved_word "unused"
      | obtain ⟨_,_,ok⟩ := bind_ok ok
      | split at ok
      | contradiction
  obtain ⟨finalB,third,rest⟩ := bind_ok rest
  have final := rebindResults_keeps third Allocated inner (fun _ _ _ h => modified h _ _ _)
  obtain ⟨op,_,done⟩ := bind_ok rest
  cases Except.ok.inj done
  exact final

end ViveProofs.CoreSyntax.StorageOp.Prepared
