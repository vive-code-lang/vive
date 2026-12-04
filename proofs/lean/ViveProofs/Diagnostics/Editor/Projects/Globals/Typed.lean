-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Receipts
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Profile

/-! An observed package definition selects the exact range of a parsed private declaration in the live text. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Surface (Decl)
open Navigation.Headers (SiteOf Compatible Written)
open Inference.Origins.Package (element_at)
open Position (Spelling)
open Lean (toJson)

theorem Original.site {f : OpenFile} {o : Owner p f} (src : Original o k d) (profile : Compatible f.index.doc.map.source d) :
    SiteOf f.index.doc.path f.index.doc.map.source d := by
  obtain ⟨_,load_⟩ := o.read src.source src.member src.syntax_
  rw [src.text] at load_
  exact Navigation.Headers.acquired (element_at load_ src.authored_) profile

structure Extent (doc : Document) (decl : Decl) where
  spelled : Written doc.path doc.map.source decl.name.line decl.name.column decl.name.text (declarationSite doc decl)
  first_ : Spelling doc.map.source (declarationSite doc decl).1
  last_ : Spelling doc.map.source (declarationSite doc decl).2
  location : address doc decl = ⟨doc.uri,⟨first_.area.start,last_.area.end⟩⟩

theorem extent (src : SiteOf doc.path doc.map.source d) (live : doc = Document.parse doc.path doc.map.source) :
    Nonempty (Extent doc d) := by
  unfold SiteOf at src
  rw [←live] at src
  obtain ⟨first_,last_,span⟩ := src.range
  rw [←live] at span
  exact ⟨⟨src,first_,last_,by rw [address,Document.atSpan,span]⟩⟩

def Extent.result {doc : Document} (e : Extent doc d) : Lean.Lsp.Location := ⟨doc.uri,⟨e.first_.area.start,e.last_.area.end⟩⟩

/-- The selected source declaration supplies its own lexical tokens
    and the exact range delivered to an observed definition request.
    Compatibility is automatic for ordinary declarations; a synthetic
    frame header may also be read by the strict value lexer. -/
theorem typed_definition (started : Started initial_)
    (history : State.Transcript input out (State.fresh provider initial_) false u xs res v)
    (member : x ∈ xs) (msg : x.message = .request rid Navigation.method params)
    (who : Navigation.Requested x.server (toJson params) f pos) (ref : Reference f.index pos k) :
    ∃ run : Navigation.Issued f.index.doc.path f, ∀ (project : Project) (idx : Index), run.reviewer.project = some project →
      project.index? f.index.doc = some idx → idx.error = none → ∃ o : Owner project f,
        ∀ d, preferred f.index.doc o.spec o.image o.source k = some d → Compatible f.index.doc.map.source d →
        Nonempty (Original o k d) ∧ ∃ site : Extent f.index.doc d, Returned (State.answer out rid (toJson site.result)) x.received () x.sent := by
  have session := (history.observed .start _ member).session
  have text := session.opened (session.selected who.live).2.1
  obtain ⟨run,valid⟩ := client started history member msg who ref
  refine ⟨run,?_⟩
  intro project idx active assigned ok
  obtain ⟨o,answer_⟩ := valid project idx active assigned ok
  refine ⟨o,?_⟩
  intro d hit agree
  obtain ⟨src⟩ := o.preferred hit
  obtain ⟨where_⟩ := extent (src.site agree) text
  refine ⟨⟨src⟩,where_,answer_ where_.result ?_⟩
  rw [Owner.target,destination,hit]
  change some (address f.index.doc d) = some where_.result
  exact congrArg some where_.location

end Projects.Globals

end ViveProofs.Diagnostics.Editor
