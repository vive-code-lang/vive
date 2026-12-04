-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues.Declarations
import ViveProofs.HostEntry.Arguments

/-!
# Canonical host roles supplied by the public binder

Binding a host value constructs each Boolean from a host bit.
Records and slices preserve the order and type of every nested
field and element. The initial argument vector therefore
satisfies the canonical host profile of the selected declaration.
-/
namespace ViveProofs.Ownership.Results.HostInputs
open Vive.Core Reference

open ViveProofs.HostEntry (Binding Items Arguments Initial)
open Vive.Compiler.Correspondence.Lexical.Owned.Results (Agrees)
open Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues

private theorem constant (xs : List α) (t : Form) : xs.map (fun _ => t) = List.replicate xs.length t := by
  induction xs <;> simp_all [List.replicate_succ]

private theorem bit (b : Bool) : Vive.Compiler.Correspondence.Lexical.Domain.boolean.contains (if b then 1 else 0) := by
  cases b <;> decide

private theorem slice {ty : Ty} {xs : List HostInput} {values : List Value}
    (e : ty.hostElement? = some elem)
    (all : TypedColumns ct (((xs.map (fun x => (elem,x))).map Prod.fst).map canonical) values) :
    Holds ct (canonical ty) (.slice values.toArray 0 values.length) := by
  have uniform : TypedColumns ct (List.replicate xs.length (canonical elem)) values := by
    simpa [Function.comp_def,constant] using all
  have items : ∀ v ∈ values.toArray, Holds ct (canonical elem) v := by simpa using uniform.uniform
  unfold Ty.hostElement? at e
  split at e <;> cases e
  · rename_i elem
    cases elem <;> exact .slice (by simp) items
  · exact .unknown

theorem binding (h : Binding rs ty x start v added) : Holds (inventory rs canonical) (canonical ty) v := by
  induction h using Binding.rec (motive_2 := fun pairs _ vs _ _ =>
    TypedColumns (inventory rs canonical) ((pairs.map Prod.fst).map canonical) vs)
  case word => exact .word
  case text => exact .text
  case boolean => exact .bit (bit _)
  case record n r _ _ _ _ declared size _ ih =>
    cases hit : columns (inventory rs canonical) n
    · exact .unlisted hit
    · obtain ⟨_,lookup,_,rfl⟩ := entry hit
      cases Option.some.inj (declared.symm.trans lookup)
      rw [List.map_fst_zip (by simp [size])] at ih
      exact ih.row hit
  case slice e _ ih => exact slice e ih
  case nil => simp [TypedColumns]
  case cons _ _ ih rest => exact TypedColumns.cons ih rest
  all_goals exact .unknown

theorem arguments (h : Arguments rs ss xs start args added) :
    ∀ i : Nat, ∀ slot, ss[i]? = some slot → slot.live →
      ∃ v, args[i]?.join = some v ∧ Holds (inventory rs canonical) (canonical slot.ty) v := by
  induction h with
  | nil => simp
  | vacant no _ ih =>
    intro i slot hit live_
    cases i with
    | zero => cases hit; rw [no] at live_; contradiction
    | succ i => exact ih i slot hit live_
  | live _ head _ ih =>
    intro i slot hit live_
    cases i with
    | zero => cases hit; exact ⟨_,rfl,binding head⟩
    | succ i => exact ih i slot hit live_

theorem initial (h : Initial g d xs slots m) : Agrees (bound g.records d) θ slots := by
  obtain ⟨_,inputs,_⟩ := h
  apply profile_ok
  intro i a in_ live_ _
  obtain ⟨v,at_,typed⟩ := arguments inputs i a in_ live_
  refine ⟨v,?_,typed⟩
  simpa [CallInventory.value_eq_join] using at_

end ViveProofs.Ownership.Results.HostInputs
