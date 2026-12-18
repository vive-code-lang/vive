-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Collection.Document

/-! The source determines the publication sequence, including each
    located name and inherited mode, as well as the final scope. -/
namespace ViveProofs.Parser.Family
open CoreSyntax.Comments (rows_iff template_mask)

namespace Collection

theorem Publishes.unique (h : Publishes path lines stmt state a) (k : Publishes path lines stmt state b) : a = b := by
  have first := Declared.definition_read.mpr h.header
  have second := Declared.definition_read.mpr k.header
  rw [h.context,h.toDefinition.marker,h.toDefinition.visibility,h.index] at first
  rw [k.context,k.toDefinition.marker,k.toDefinition.visibility,k.index] at second
  have pair := Except.ok.inj (first.symm.trans second)
  have left := (Body.read_iff (path:=path)).mpr h.body
  have right := (Body.read_iff (path:=path)).mpr k.body
  rw [h.index] at left
  rw [k.index] at right
  have bodies := Except.ok.inj (left.symm.trans right)
  have at_ := h.index.trans k.index.symm
  have context := h.context.trans k.context.symm
  have mode := h.mode.trans k.mode.symm
  have roles := h.roles.trans k.roles.symm
  have staged : a.assembly = b.assembly := by rw [h.toDefinition.marker,k.toDefinition.marker,at_]
  have exported : a.exported = b.exported := by rw [h.toDefinition.visibility,k.toDefinition.visibility,at_]
  have text : a.headerText = b.headerText := by rw [h.text,k.text,at_]
  cases a; cases b
  simp_all

private theorem kind_unique (h : Kind row a) (k : Kind row b) : a = b := by
  cases a <;> cases b <;> simp_all [Kind]

theorem Visit.deterministic {hidden : Std.HashSet Nat} (h : Visit path lines mask s xs t) (k : Visit path lines mask s ys u)
    (live : s.pos < lines.size) (ok : Mask hidden mask) : xs = ys ∧ t = u := by
  refine ⟨?_,Except.ok.inj ((h.run live ok).symm.trans (k.run live ok))⟩
  cases h with
  | named _ _ _ kind one =>
    cases k with
    | named _ _ _ kind' two =>
      cases kind_unique kind kind'
      rw [one.unique two]
    | hidden _ | selected _ _ _ | other _ _ _ _ => contradiction
  | hidden _ | selected _ _ _ | other _ _ _ _ => cases k <;> first | rfl | contradiction

theorem Walk.deterministic (h : Walk path lines mask s xs t) (k : Walk path lines mask s ys u)
    (eof : t.pos = u.pos) (ok : Mask hidden mask) : xs = ys ∧ t = u := by
  induction h generalizing ys u with
  | here =>
    cases k with
    | here => exact ⟨rfl,rfl⟩
    | next live step rest => have := step.forward live; have := rest.forward; omega
  | next live step rest ih =>
    cases k with
    | here => have := step.forward live; have := rest.forward; omega
    | next _ step' rest' =>
      obtain ⟨rfl,rfl⟩ := step.deterministic step' live ok
      obtain ⟨rfl,rfl⟩ := ih rest' eof
      exact ⟨rfl,rfl⟩

theorem Document.deterministic (h : Document path text a xs s) (k : Document path text b ys t) :
    a = b ∧ xs = ys ∧ s = t := by
  have eq := (rows_iff.mpr h.input).symm.trans (rows_iff.mpr k.input)
  subst b
  exact ⟨rfl,h.walk.deterministic k.walk (h.eof.trans k.eof.symm) (fun _ => template_mask)⟩

end Collection

end ViveProofs.Parser.Family
