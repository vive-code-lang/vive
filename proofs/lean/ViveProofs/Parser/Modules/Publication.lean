-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Modules.Items

/-! Published declarations keep their source intervals. The single
    namespace includes the built-in Bool, every declared value name,
    every projection member and the new place entries. -/
namespace ViveProofs.Parser.Modules
open Vive.Surface (Decl)
open Declarations (declaredNames)

private theorem weave (vs ps : List String) (tail : List.Perm xs (ys ++ zs)) :
    ((vs ++ ps) ++ xs).Perm ((vs ++ ys) ++ (ps ++ zs)) := by
  apply (tail.append_left _).trans
  have swap : (ps ++ ys).Perm (ys ++ ps) := List.perm_append_comm
  simpa [List.append_assoc] using (swap.append_right zs).append_left vs

theorem allNames_perm (events : List (Event Decl)) :
    (allNames events).Perm (declaredNames (values events) ++ placeNames (places events)) := by
  induction events with
  | nil => exact .nil
  | cons event xs ih =>
    have mix := weave (event.value.elim [] Declarations.namesOf) (placeNames event.entries) ih
    cases h : event.value <;>
      simpa [allNames,names,h,values,places,declaredNames,placeNames,List.filterMap_append] using mix

theorem Distinct.both (h : Distinct xs) :
    (("Bool" :: declaredNames (values xs)) ++ placeNames (places xs)).Nodup :=
  ((allNames_perm xs).cons "Bool").nodup_iff.mp h

theorem Distinct.values (h : Distinct xs) : Declarations.Distinct (Modules.values xs) := by
  exact (List.pairwise_append.mp h.both).1

theorem Defined.distinct (h : Defined file path role mixed initial s ds final t) : Declarations.Distinct ds.toList := by
  obtain ⟨_,_,eq,_,names⟩ := h
  rw [←eq]
  exact names.values

theorem Items.member (h : Items file path role mixed scalar s xs t) (ok : Context s) (mem : d ∈ values xs) :
    ∃ u v, Span s u ∧ Declarations.Item Declarations.completeBodies path role u d v ∧ Span v t := by
  induction h with
  | stop => simp [values] at mem
  | next _ first tail ih =>
    have p := first.span ok
    cases first with
    | value _ head =>
      change d ∈ _ :: values _ at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨_,_,.refl,head,Items.span tail (ok.next p)⟩
      · obtain ⟨_,_,before,decl,after⟩ := ih (ok.next p) rest
        exact ⟨_,_,p.trans before,decl,after⟩
    | entries =>
      obtain ⟨_,_,before,decl,after⟩ := ih (ok.next p) mem
      exact ⟨_,_,p.trans before,decl,after⟩

theorem Defined.member (h : Defined file path role mixed initial s ds final t) (ok : Context s) (mem : d ∈ ds) :
    ∃ u v, Span s u ∧ Declarations.Item Declarations.completeBodies path role u d v ∧ Span v t := by
  obtain ⟨_,rows,eq,_⟩ := h
  exact rows.member ok (eq.symm ▸ Array.mem_toList_iff.mpr mem)

end ViveProofs.Parser.Modules
