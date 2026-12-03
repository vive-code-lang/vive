-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface
import ViveProofs.Text.Document

/-! The transported body is sliced from the authored document at
    its declaration coordinates. Both token sites must designate
    characters and the last token must fit before the end of text. -/

namespace ViveProofs.Inference.Package

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (schemeText)
open Authoring (Document)

open Text.Document (Coordinate coordinate_iff At Indexed indexed TokenAt fragment)

def wrap (module source : String) := "module " ++ module ++ ";\n" ++ source ++ "\n"

def Extent (doc : Document) (d : Decl) (first stop : Nat) :=
  ∃ last, Coordinate doc d.span.1.toSite first ∧ Coordinate doc d.span.2.toSite last ∧ first ≤ last ∧
    stop = last + d.span.2.text.length ∧ stop ≤ doc.characterLength

def SourceText (doc : Document) (src : ParsedModule) (d : Decl) (text : String) :=
  ∃ first stop, Extent doc d first stop ∧
    text = wrap src.name.text (doc.extractCharacters first stop)

theorem text_iff (path : String) (doc : Document) (src : ParsedModule) (d : Decl) (text : String) :
    schemeText path doc src d = .ok text ↔ SourceText doc src d text := by
  unfold schemeText SourceText Extent
  simp only [← coordinate_iff]
  cases a : doc.characterOffset? d.span.1.toSite <;>
    cases b : doc.characterOffset? d.span.2.toSite <;>
      simp [wrap,Bind.bind,Except.bind,pure,Except.pure]
  split <;> simp_all [eq_comm,and_assoc]; omega

/-- Identify the copied text directly by the Unicode scalars at the
    two line and column positions of the declaration. -/
def Authored (input : String) (src : ParsedModule) (d : Decl) (out : String) :=
  ∃ first last, At input d.span.1.toSite first ∧ At input d.span.2.toSite last ∧
    first ≤ last ∧ last+d.span.2.text.length ≤ input.length ∧
    out = wrap src.name.text (fragment input first (last+d.span.2.text.length))

theorem source_iff (h : Indexed input doc) (src : ParsedModule) (d : Decl) (text : String) :
    SourceText doc src d text ↔ Authored input src d text := by
  unfold SourceText Extent Authored
  simp only [← coordinate_iff,h.offset_iff,h.length]
  constructor
  · rintro ⟨i,_,⟨j,first,last,le,rfl,inside⟩,eq⟩
    rw [h.extract (by omega) inside] at eq
    exact ⟨i,j,first,last,le,inside,eq⟩
  · rintro ⟨i,j,first,last,le,inside,eq⟩
    refine ⟨i,_,⟨j,first,last,le,rfl,inside⟩,?_⟩
    rwa [h.extract (by omega) inside]

theorem authored_iff (path input : String) (src : ParsedModule) (d : Decl) (text : String) :
    schemeText path (Document.ofString input) src d = .ok text ↔ Authored input src d text :=
  (text_iff ..).trans (source_iff (indexed input) src d text)

theorem slice (path input : String) (src : ParsedModule) (d : Decl)
    (start : TokenAt input d.span.1 i) (last : TokenAt input d.span.2 j) (order : i ≤ j) :
    schemeText path (Document.ofString input) src d = .ok (wrap src.name.text ((Document.ofString input).slice d.span)) := by
  apply (authored_iff ..).mpr
  exact ⟨i,j,start.point,last.point,order,last.bound,congrArg _ ((indexed input).slice start last order)⟩

end ViveProofs.Inference.Package
