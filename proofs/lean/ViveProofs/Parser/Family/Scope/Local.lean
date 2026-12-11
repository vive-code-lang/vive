-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Union
import ViveProofs.Parser.Family.Collection.Origin

/-! Module-local shadowing. The local prepass is avoided when
    the masked file contains no named definition. Every local
    entry would itself have triggered that prepass. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (PublishedTemplates TemplateScope DeclarationFamilies declarationFamilies)
open Vive.Surface.Frame.FamilyDirective (defines)
open Vive.Source.Comments (templateRows templateMask)
open CoreSyntax.Comments (Input rows_iff)
open Collection (Origin Collected)

namespace Scope

@[simp] theorem empty_lookup : ({} : TemplateScope).lookup? n = none := by
  simp [TemplateScope.lookup?,PublishedTemplates.lookup?,PublishedTemplates.providers,Thunk.pure,Thunk.get]

def Own (src : String) := ∃ lines row, Input src lines ∧ row ∈ lines ∧ Directive.Defines row

private theorem own_iff : (templateRows src).1.any (fun line => defines line.toSubstring) ↔ Own src := by
  simp only [Own,←rows_iff,Array.any_eq_true,Directive.defines_row]
  simp [Array.mem_iff_getElem]
  constructor
  · rintro ⟨i,h,hit⟩; exact ⟨_,⟨i,h,rfl⟩,hit⟩
  · rintro ⟨_,⟨i,h,rfl⟩,hit⟩; exact ⟨i,h,hit⟩

theorem own_of_origin (h : Origin file src key d) : Own src := by
  obtain ⟨lines,e,_,_,input,_,see,pub,_⟩ := h.publication
  have tag := see.2.1
  rw [getElem!_pos lines e.index pub.live] at tag
  exact ⟨lines,_,input,Array.getElem_mem pub.live,tag⟩

def prepare (file src : String) (imports : TemplateScope) :=
  Vive.Surface.Frame.Collection.scope file (templateRows src).1 (templateMask (templateRows src)) imports

inductive Layers (file src : String) (imports : TemplateScope) : TemplateScope → Prop
  | imported (no : ¬Own src) : Layers file src imports imports
  | added (yes : Own src) (local_ : Collected file src defs) : Layers file src imports (imports.extend defs)

theorem layers_iff : prepare file src deps = .ok env ↔ Layers file src deps env := by
  classical
  unfold prepare Vive.Surface.Frame.Collection.scope
  simp only [own_iff]
  by_cases own : Own src
  · rw [if_pos own]
    change (declarationFamilies file src >>= fun defs => pure (deps.extend defs)) = .ok env ↔ _
    constructor
    · intro got
      obtain ⟨defs,read,done⟩ := Vive.Core.Result.bind_ok got
      cases done
      exact .added own (Collection.collected_iff.mp read)
    · intro h
      cases h with
      | imported no => contradiction
      | added _ local_ => rw [Collection.collected_iff.mpr local_]; rfl
  · rw [if_neg own]
    constructor
    · rintro ⟨⟩; exact .imported own
    · intro h; cases h <;> first | rfl | contradiction

private theorem extended (s : TemplateScope) (defs : DeclarationFamilies) (n : String) :
    (s.extend defs).lookup? n = (defs[n]? <|> s.lookup? n) := by
  unfold TemplateScope.lookup? TemplateScope.extend
  dsimp only
  rw [overlay]
  cases defs[n]? <;> rfl

theorem Layers.lookup (h : Layers file src deps env) :
    env.lookup? n = some d ↔ Prefer (Origin file src n) (deps.lookup? n = some ·) d := by
  cases h with
  | imported none_ =>
    have no : Empty (Origin file src n) := fun _ h => none_ (own_of_origin h)
    simp [Prefer,no d,no]
  | added yes local_ =>
    have read := Collection.collected_iff.mpr local_
    rw [extended,choose]
    simp only [Prefer,Empty,Collection.lookup_iff read]

theorem checked (file src imports) : Total.Result file (prepare file src imports) := by
  unfold prepare Vive.Surface.Frame.Collection.scope
  split
  · exact (Collection.checked {}).bind (by intros; trivial)
  · trivial

end Scope

end ViveProofs.Parser.Family
