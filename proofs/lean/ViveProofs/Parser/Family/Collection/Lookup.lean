-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Collection.Trace

/-! The environment contains exactly the initial bindings and the
    fresh publications along the walk. Duplicate declarations are
    refused, so each new name identifies one source entry. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (DeclarationFamily)
open Std (HashMap)

namespace Collection

def Has (path : String) (xs : List Entry) (key : String) (member : DeclarationFamily) :=
  ∃ e ∈ xs, e.name.text = key ∧ e.family path = member

private theorem joined : Has path (xs++ys) key d ↔ Has path xs key d ∨ Has path ys key d := by
  simp [Has,or_and_right,exists_or]

theorem Visit.lookup (h : Visit path lines mask s xs t) :
    t.families[n]? = some d ↔ s.families[n]? = some d ∨ Has path xs n d := by
  cases h with
  | @named stmt e _ _ _ _ one =>
    by_cases same : e.name.text = n
    · subst n
      simp [Entry.insert,Has,one.fresh]
    · simp [Entry.insert,Has,HashMap.getElem?_insert,same]
  | hidden _ | selected _ _ _ _ | other _ _ _ _ => simp [Has]

theorem Walk.lookup (h : Walk path lines mask s xs t) :
    t.families[n]? = some d ↔ s.families[n]? = some d ∨ Has path xs n d := by
  induction h with
  | here => simp [Has]
  | next _ step _ ih => rw [ih,step.lookup,joined,or_assoc]

theorem Walk.fresh (h : Walk path lines mask s xs t) (mem : e ∈ xs) : s.families[e.name.text]? = none := by
  obtain ⟨_,_,prior,_,_,no⟩ := h.prefix_state mem
  cases k : s.families[e.name.text]? with
  | none => rfl
  | some d =>
    have := prior.lookup.mpr (.inl k)
    rw [no] at this; cases this

def Unique (xs : List Entry) := (xs.map (·.name.text)).Nodup

theorem Walk.unique (h : Walk path lines mask s xs t) : Unique xs := by
  induction h with
  | here => simp [Unique]
  | next _ step rest ih =>
    cases step with
    | named =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih⟩
      intro hit
      obtain ⟨e,m,eq⟩ := List.mem_map.mp hit
      have absent := rest.fresh m
      rw [eq] at absent
      simp [Entry.insert] at absent
    | hidden _ | selected _ _ _ _ | other _ _ _ _ => exact ih

theorem Walk.count (h : Walk path lines mask s xs t) : t.families.size = s.families.size + xs.length := by
  induction h with
  | here => simp
  | next _ step _ ih =>
    cases step with
    | named _ _ _ _ one =>
      have fresh := one.fresh
      rw [ih]
      simp [Entry.insert,HashMap.size_insert,HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,fresh]; omega
    | hidden _ | selected _ _ _ _ | other _ _ _ _ => exact ih

end Collection

end ViveProofs.Parser.Family
