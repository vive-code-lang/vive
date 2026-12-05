-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Operands
import ViveProofs.CoreSyntax.StorageOp.Prepared.Literals
import Vive.Core.Check.Elaboration.Target

/-! Preparation of one call numbers source operands and materializes
    its discarded results, windows and temporary loans. An upgrade
    of a loan or a change of its roots keeps the original name. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core Check.Elaboration
open Result (bind_ok forIn_inv)

private def slotNames (xs : Array Slot) := xs.toList.map (·.name)

private theorem updated (xs : Array Slot) (n) (v) :
    slotNames (xs.set! n {xs[n]! with origins := v}) = slotNames xs := by
  apply List.ext_getElem?
  intro i
  simp only [slotNames,List.getElem?_map,Array.getElem?_toList,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  by_cases eq : n = i
  · subst i
    by_cases bound : n < xs.size
    · rw [if_pos rfl,if_pos bound,getElem!_pos xs n bound,getElem?_pos xs n bound]; rfl
    · simp [bound,getElem?_neg xs n bound]
  · simp [eq]

private theorem upgraded (h : Inventory (xs : Array Slot).toList) (i : Nat) :
    Inventory (xs.modify i fun s => {s with ty := .mutbytes}).toList := by
  rw [Array.toList_modify]
  exact h.update (fun s => {s with ty := .mutbytes}) (fun _ => rfl) i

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
  obtain ⟨⟨key,spelled⟩,rest⟩ := target_selected hit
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
        | exact upgraded prior _
        | apply Inventory.push (Inventory.push prior (loan true _)); right; reserved_word "slice"
        | apply Inventory.push prior
          first
          | exact loan _ _
          | right; reserved_word "unused"
          | right; reserved_word "slice"
      | obtain ⟨_,_,ok⟩ := bind_ok ok
      | split at ok
      | contradiction
  obtain ⟨finalB,third,rest⟩ := bind_ok rest
  have final : Allocated finalB := by
    apply forIn_inv third Allocated inner
    intro token _ builder _ prior ok
    split at ok
    · obtain ⟨i,_,ok⟩ := bind_ok ok
      cases Except.ok.inj ok
      exact Inventory.same prior (updated builder.slots i _)
    · cases Except.ok.inj ok; exact prior
  obtain ⟨op,_,done⟩ := bind_ok rest
  dsimp only at done
  repeat' first
    | cases Except.ok.inj done; exact final
    | obtain ⟨_,_,done⟩ := bind_ok done
    | split at done
    | contradiction

end ViveProofs.CoreSyntax.StorageOp.Prepared
