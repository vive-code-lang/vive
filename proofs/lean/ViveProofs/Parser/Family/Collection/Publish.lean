-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Collection.Entry

/-! The production collector publishes precisely a well-formed fresh
    definition, in the arithmetic state and template context of the
    current declaration. -/
namespace ViveProofs.Parser.Family
open Vive.Surface (Site failAt)
open Vive.Surface.Frame (FamilyBody DeclarationFamilies)
open Vive.Surface.Frame.Collection (State publish misplaced)
open Vive.Surface.Frame.DeclarationFamily (readLine header)
open Total (Result)

namespace Collection

private theorem fresh_iff {fs : DeclarationFamilies} : ¬fs.contains n ↔ fs[n]? = none := by
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  cases fs[n]? <;> simp

theorem Publishes.run (h : Publishes path lines statements s e) :
    publish path lines statements s = .ok (e.insert path s) := by
  have source := Declared.header_iff.mpr h.header
  have region := (Body.read_iff (path:=path)).mpr h.body
  have clean := clean_iff.mpr h.allowed
  have unique := fresh_iff.mpr h.fresh
  simp only [publish,←h.index,←h.context,source,if_neg unique,region,clean,if_neg (h.context ▸ h.once),bind,Except.bind,pure,Except.pure]
  unfold Entry.insert Entry.family
  rw [h.mode]

theorem publish_iff (live : s.pos < lines.size) : publish path lines stmt s = .ok next_ ↔
    ∃ e, Publishes path lines stmt s e ∧ e.insert path s = next_ := by
  constructor
  · intro run
    unfold publish at run
    obtain ⟨⟨name,params⟩,head,read⟩ := Vive.Core.Result.bind_ok run
    dsimp only at read
    by_cases seen : s.families.contains name.text
    · simp [seen,failAt,bind,Except.bind] at read
    simp only [if_neg seen,pure_bind] at read
    obtain ⟨part,parsed,done⟩ := Vive.Core.Result.bind_ok read
    cases nested : part.rows.findIdx? (fun row => misplaced stmt (row.drop part.indent)) with
    | some j => simp [nested,failAt,bind,Except.bind] at done
    | none =>
      by_cases multiple : (stmt && (part.rows.filter Vive.Surface.Frame.Collection.bodyMarker).size > 1) = true
      · simp [nested,multiple,failAt,bind,Except.bind] at done
      let entry : Entry := ⟨s.pos,name,params,part,stmt,s.arithmetic⟩
      have ok : Definition path lines entry :=
        ⟨live,Declared.header_iff.mp head,Body.read_iff.mp parsed,clean_iff.mp nested⟩
      refine ⟨entry,⟨ok,rfl,rfl,rfl,fresh_iff.mp seen,multiple⟩,?_⟩
      simp only [nested,if_neg multiple,pure_bind,pure,Except.pure] at done
      exact Except.ok.inj done
  · rintro ⟨e,ok,rfl⟩; exact ok.run

theorem publish_checked (path lines stmt s) : Result path (publish path lines stmt s) := by
  unfold publish
  refine (Declared.signature_checked ..).bind ?_
  rintro ⟨n,args⟩ _
  dsimp only
  by_cases dup : s.families.contains n.text
  · rw [if_pos dup]
    exact Result.syntaxError n.toSite s!"duplicate family '{n.text}'"
  simp only [if_neg dup,pure_bind]
  refine (Body.checked ..).bind ?_
  intro b _
  split
  next j _ => exact Result.syntaxError (Site.atPosition (s.pos+1+j+1) 1) "unexpected module directive in a template"
  next =>
    split
    · exact Result.syntaxError n.toSite "a fragment can contain only one ..body"
    · trivial

end Collection

end ViveProofs.Parser.Family
