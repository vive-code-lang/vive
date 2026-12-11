-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Operands
import ViveProofs.CoreSyntax.StorageOp.Prepared.Literals
import Vive.Core.Check.Elaboration.Calls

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
    apply forIn_inv first (fun st => Allocated st.1) start
    rintro ⟨token,formal⟩ _ ⟨builder,targets⟩ _ prior ok
    dsimp only at ok
    split at ok
    · cases Except.ok.inj ok; exact prior
    · obtain ⟨⟨tmp,t⟩,used,ok⟩ := bind_ok ok
      obtain ⟨⟨places,n⟩,place,ok⟩ := bind_ok ok
      cases Except.ok.inj ok
      have mark := actual fields (literal prior used) place
      exact mark
  obtain ⟨ops,_,rest⟩ := bind_ok rest
  obtain ⟨types,_,rest⟩ := bind_ok rest
  obtain ⟨⟨actuals,secondB,loans,drops,targets⟩,second,rest⟩ := bind_ok rest
  have inner : Allocated secondB := by
    apply forIn_inv second (fun st => Allocated st.2.1) left
    rintro ⟨⟨operand,formal⟩,pos⟩ _ ⟨_,work,stored,ds,ns⟩ _ prior ok
    dsimp only at ok prior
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
  have final : Allocated finalB := by
    apply forIn_inv third Allocated inner
    intro token _ builder _ prior ok
    dsimp only at ok
    split at ok
    · obtain ⟨i,_,ok⟩ := bind_ok ok
      cases Except.ok.inj ok
      exact modified prior _ _ _
    · cases Except.ok.inj ok; exact prior
  obtain ⟨op,_,done⟩ := bind_ok rest
  dsimp only at done
  repeat' first
    | cases Except.ok.inj done; exact final
    | obtain ⟨_,_,done⟩ := bind_ok done
    | split at done
    | contradiction

end ViveProofs.CoreSyntax.StorageOp.Prepared
