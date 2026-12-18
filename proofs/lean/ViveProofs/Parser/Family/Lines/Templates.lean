-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Substitution
import ViveProofs.Parser.Family.Lines.Static
import ViveProofs.Parser.Family.Lines.Providers
import ViveProofs.Parser.Family.Output.Index

/-! Each output copy contributes one physical row per source
    template row. The lexical boundaries
    and every substituted tuple preserve this property. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines

theorem Environment.scoped_ (h : Environment env) : Environment (Vive.Surface.Frame.Assembly.bindings raw i env) := by
  unfold Vive.Surface.Frame.Assembly.bindings
  split
  · intro k v eq; simp at eq
  · exact h

theorem instance_ (copy : Output.Instance u pad which out) (template_ : Written u.family.body.toList)
    (bindings : Environment u.bindings) (padding_ : Single pad) : OutputRows out := by
  intro r mem
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,src⟩ := copy.member hit
  exact substituted src (template_.at_ _) padding_ bindings.scoped_

theorem beginFamily (line f) : OutputRows [Vive.Surface.Frame.FamilyOutput.beginFamily line f] := by
  intro r hit
  rw [List.mem_singleton.mp hit]
  exact (by decide : Single "namespace")

theorem enter (n : Nat) : OutputRows [Vive.Surface.Frame.FamilyOutput.enter n] := by
  intro r hit
  rw [List.mem_singleton.mp hit]
  exact (by decide : Single "namespace")

theorem dedent (n : Nat) : OutputRows [Vive.Surface.Frame.FamilyOutput.dedent n] := by
  intro r hit
  rw [List.mem_singleton.mp hit]
  exact (by decide : Single "end namespace")

theorem named (call : Declared.Document (Declared.Application origin fs false) path src n u) (defs : Providers fs)
    (emit : Output.Named u k rows) : OutputRows rows := by
  obtain ⟨body_,copy,rfl⟩ := emit
  have out := instance_ copy (defs _ _ call.resolves.1) (arguments call) (by decide : Single "")
  exact ((beginFamily k.line u.family).append out).append (dedent k.line)

theorem indexedRows {xs : List (Array String)} (valid : ∀ x ∈ xs, Written x.toList) :
    ∀ x ∈ xs.zipIdx, Written x.1.toList := by
  rintro ⟨v,i⟩ mem
  obtain ⟨_,_,eq⟩ := List.mem_zipIdx mem
  rw [eq]
  exact valid _ (List.getElem_mem _)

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
    obtain ⟨_,src,rfl⟩ := first
    exact (((enter _).append (item src template_ head)).append (dedent _)).append (ih tail)

theorem selection (src : Block path lines start b) (input : Written lines.toList)
    (emit : Output.Selection path b out) : OutputRows out := by
  have values := block src
  obtain ⟨_,_,_,region⟩ := src
  exact copies emit (body input region) values

end Lines

end ViveProofs.Parser.Family
