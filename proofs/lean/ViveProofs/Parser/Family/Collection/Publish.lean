-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Collection.Entry

/-! The production collector publishes precisely a well-formed fresh
    definition, in the arithmetic state and template context of the
    current declaration. -/
namespace ViveProofs.Parser.Family
open Vive.Surface (Site failAt)
open Vive.Surface.Frame (FamilyBody DeclarationFamilies)
open Vive.Surface.Frame.Collection (State publish misplacedAt?)
open Vive.Surface.Frame.DeclarationFamily (readLine header)
open Total (Result)

namespace Collection

private theorem fresh_iff {fs : DeclarationFamilies} : ¬fs.contains n ↔ fs[n]? = none := by
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  cases fs[n]? <;> simp

theorem Publishes.run (h : Publishes path lines statements s e) :
    publish path lines statements s = .ok (e.insert path s) := by
  cases e
  cases h.index
  have marker := h.toDefinition.marker
  dsimp only at marker
  cases marker
  have source := Declared.definition_read.mpr h.header
  have region := (Body.read_iff (path:=path)).mpr h.body
  have clean := (validate_iff (path:=path)).mpr h.allowed
  have unique := fresh_iff.mpr h.fresh
  simp only [publish,←h.context,←h.toDefinition.visibility,source,if_neg unique,region,clean,if_neg (h.context ▸ h.once),bind,Except.bind,pure,Except.pure]
  unfold Entry.insert Entry.family
  rw [h.mode,h.roles]

attribute [local irreducible] Vive.Source.RowHead.after?

theorem publish_iff (live : s.pos < lines.size) : publish path lines stmt s = .ok next_ ↔
    ∃ e, Publishes path lines stmt s e ∧ e.insert path s = next_ := by
  constructor
  · intro run
    unfold publish at run
    obtain ⟨⟨name,params,keys⟩,head,read⟩ := Vive.Core.Result.bind_ok run
    dsimp only at read
    by_cases seen : s.families.contains name.text
    · simp [seen,failAt,bind,Except.bind] at read
    simp only [if_neg seen,pure_bind] at read
    obtain ⟨part,parsed,done⟩ := Vive.Core.Result.bind_ok read
    obtain ⟨_,nested,done⟩ := Vive.Core.Result.bind_ok done
    by_cases multiple : (stmt && (part.rows.filter Vive.Surface.Frame.Collection.bodyMarker).size > 1) = true
    · simp [multiple,failAt,bind,Except.bind] at done
    let entry : Entry := ⟨s.pos,name,params,part,stmt,s.arithmetic,keys,
      Vive.Surface.Frame.FamilyDirective.assembly lines[s.pos]!.toSubstring,
      Vive.Surface.Frame.FamilyDirective.starts lines[s.pos]!.toSubstring "pub",s.roles⟩
    have ok : Definition path lines entry :=
      ⟨live,Directive.assembly_row _,Directive.starts_row _,Declared.definition_read.mp head,Body.read_iff.mp parsed,validate_iff.mp nested⟩
    refine ⟨entry,⟨ok,rfl,rfl,rfl,rfl,fresh_iff.mp seen,multiple⟩,?_⟩
    simp only [if_neg multiple,pure_bind,pure,Except.pure] at done
    exact Except.ok.inj done
  · rintro ⟨e,ok,rfl⟩; exact ok.run

theorem publish_checked (path lines stmt s) : Result path (publish path lines stmt s) := by
  unfold publish
  refine (Declared.definition_checked ..).bind ?_
  rintro ⟨n,args,keys⟩ _
  dsimp only
  by_cases dup : s.families.contains n.text
  · rw [if_pos dup]
    exact Result.syntaxError n.toSite s!"duplicate family '{n.text}'"
  simp only [if_neg dup,pure_bind]
  refine (Body.checked path lines _ (Vive.Surface.Frame.FamilyDirective.assembly lines[s.pos]!.toSubstring)).bind ?_
  intro b _
  have ok : Result path (Vive.Surface.Frame.Collection.validate path b
      (Vive.Surface.Frame.FamilyDirective.assembly lines[s.pos]!.toSubstring)) := by
    unfold Vive.Surface.Frame.Collection.validate
    split
    · exact Result.syntaxError _ _
    · trivial
  apply ok.bind
  intro _ _
  split
  · exact Result.syntaxError n.toSite "a fragment can contain only one ..body"
  · trivial

end Collection

end ViveProofs.Parser.Family
