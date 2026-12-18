-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Expansion.Address
import ViveProofs.CoreSyntax.Headers.Frame

/-! The physical header preparation first decides whether the
    source has an expansion. It reads the selected text once,
    mapping calls back through its generated origins. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts FrameSource FrameInterface FamilyMap prepareFrame)
open Vive.Surface.Frame (TypeNames Callables TemplateScope)
open Vive.Core.Result (bind_ok)
namespace Loader
open CoreSyntax.Headers (Bound mapped)
open Fragment (packed joined)

def Original (file : Option String) (text : String) (deps : TemplateScope) (codes : Vive.Surface.Frame.Codes := {}) :=
  ¬Directive.Requested text ∨ Expansion.Plain (file.getD "<source>") text deps codes

inductive Ready (text : String) (file : Option String) (deps : TemplateScope) (exports : Bool) (types : Vive.Source.HeaderBindings) :
    FrameSource → optParam Vive.Surface.Frame.Codes {} → Prop
  | authored (original : Original file text deps codes) (headers : Bound text file exports types id p codes) :
      Ready text file deps exports types p codes
  | generated (changed : Expansion.File file text deps rows codes)
      (headers : Bound (joined rows) file exports (types.expanded (Expansion.capturedRows file deps rows)) id raw codes) :
      Ready text file deps exports types (mapped (Expansion.capturedRows file deps rows) raw) codes

theorem prepare_iff : prepareFrame text file deps exports types codes = .ok p ↔ Ready text file deps exports types p codes := by
  rw [CoreSyntax.Headers.prepareFrame_iff]
  constructor
  · rintro (⟨plain,body⟩|⟨_,_,res,body,rfl⟩)
    · exact .authored (Expansion.original_iff.mp plain) body
    · obtain ⟨_,changed,rfl⟩ := Expansion.source_iff.mp res
      exact .generated changed body
  · intro frame
    cases frame with
    | authored original headers => exact .inl ⟨Expansion.original_iff.mpr original,headers⟩
    | generated changed headers => exact .inr ⟨_,_,Expansion.source_iff.mpr ⟨_,changed,rfl⟩,headers,rfl⟩

theorem Ready.expand (prep : Ready text file deps exports types p codes) :
    Vive.Source.expandFrame file text deps codes = .ok p.expansion := by
  cases prep with
  | authored no headers =>
    rw [headers.unexpanded]
    exact Expansion.original_iff.mpr no
  | generated changed => exact Expansion.source_iff.mpr ⟨_,changed,rfl⟩

theorem Ready.selected (prep : Ready text file deps exports types p codes) (hit : p.expansion = some e) :
    ∃ rows headers, Expansion.File file text deps rows codes ∧ Expansion.capturedRows file deps rows = e ∧
      Bound (joined rows) file exports (types.expanded e) id headers codes ∧
      mapped e headers = p := by
  cases prep with
  | authored _ headers => simp [headers.unexpanded] at hit
  | generated site hd => cases hit; exact ⟨_,_,site,rfl,hd,rfl⟩

theorem Ready.addresses_iff (prep : Ready text file deps exports types p codes) (loaded : p.expansion = some e) :
    e.site? (i+1) = some site ↔ ∃ addr r, Expansion.Reached file text deps i addr r codes ∧ r.origin = site :=
  Expansion.addresses_iff (prep.expand.trans (congrArg Except.ok loaded))

end Loader

end ViveProofs.Parser.Family
