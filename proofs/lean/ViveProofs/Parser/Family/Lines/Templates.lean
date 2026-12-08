-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Substitution
import ViveProofs.Parser.Family.Lines.Static
import ViveProofs.Parser.Family.Lines.Providers
import ViveProofs.Parser.Family.Output.Source

/-! Each output copy contributes one physical row per source
    template row. Arithmetic-mode directives at its boundaries
    and every substituted tuple preserve this property. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Surface.Frame.FamilyOutput (marker)

theorem Environment.scoped_ (h : Environment env) : Environment (Vive.Surface.Frame.Assembly.bindings raw indent i env) := by
  unfold Vive.Surface.Frame.Assembly.bindings
  split
  · intro k v eq; simp at eq
  · exact h

theorem instance_ (copy : Output.Instance u pad out) (template_ : Written u.family.body.toList)
    (bindings : Environment u.bindings) (padding_ : Single pad) : OutputRows out := by
  intro r mem
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,src⟩ := copy.member hit
  exact substituted src (template_.at_ _) padding_ bindings.scoped_

theorem marks (line previous next) : OutputRows (Output.marks line previous next) := by
  unfold Output.marks
  split
  · simp [OutputRows]
  · intro r mem
    rw [List.mem_singleton.mp mem]
    change Single (Vive.Surface.Frame.arithmeticLine next)
    obtain ⟨word, ambient⟩ := next
    cases word <;> cases ambient <;> decide

theorem named (call : Declared.Document (Declared.Application origin fs false) path src n u) (defs : Providers fs)
    (emit : Output.Named u k mode rows) : OutputRows rows := by
  obtain ⟨body_,final,copy,_,rfl⟩ := emit
  have out := instance_ copy (defs _ _ call.resolves.1) (arguments call) (by decide : Single "")
  exact ((marks k mode u.family.arithmetic).append out).append (marks k final (u.after?.getD mode))

private theorem item (copy : Output.Item path b vs out) (template_ : Written b.body.rows.toList)
    (data : Written vs.toList) : OutputRows out := by
  intro r mem
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,src⟩ := copy.member hit
  exact substituted src (template_.at_ _) (by decide : Single "")
    (selectedColumns _ data (env:={}) (by intro k v eq; simp at eq)).scoped_

private theorem copies (emit : Output.Copies path b sets out) (template_ : Written b.body.rows.toList)
    (data : ∀ vs ∈ sets, Written vs.toList) : OutputRows out := by
  induction emit with
  | empty => simp [OutputRows]
  | next first _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp data
    exact (item first template_ head).append (ih tail)

theorem selection (src : Block path lines start b) (input : Written lines.toList)
    (emit : Output.Selection path b out) : OutputRows out := by
  have values := block src
  obtain ⟨_,_,_,region⟩ := src
  exact copies emit (body input region) values

end Lines

end ViveProofs.Parser.Family
