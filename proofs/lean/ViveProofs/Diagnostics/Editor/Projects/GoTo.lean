-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Lexical

/-! The editor definition response locates the authored lexical binder in the current document for every reader and package configuration. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects
open Vive.Editor
open Vive.Surface (CheckedFunction)
open Inference.Origins (Key)
open Inference.Origins.Package (InUnit)
open Navigation (Target Bound Requested Endpoints)
open State (Transcript)
open Lean (toJson)

inductive Started : Option Project → Prop
  | direct : Started none
  | loaded (ok : Returned (Project.load args) u project v) : Started (some project)

theorem Started.reviewed (s : Started p) : Reviewed p := by
  cases s with
  | direct => simp [Reviewed]
  | loaded ok => exact Projects.reviewed ok

def Parsed (file text : String) (m : Vive.Surface.ParsedModule) :=
  (∃ physical frame, ViveProofs.Parser.Modules.Document file text physical m frame) ∨
    (∃ physical, Effects.Package.Manifest.Read true file physical text m)

/-- An occurrence and its binder in one original declaration of the
    live client buffer. Both readers are specified at the parser
    boundary, prior to namespacing, expansion or registration. -/
def InSource (text : String) (f : CheckedFunction) (k : Key) (t : Vive.Surface.Token) :=
  ∃ m, Parsed f.path text m ∧ InUnit m f.decl.name.toSite k t

theorem Located.original {b : Bound d f p s} (h : Located initial_ b) :
    InSource d.map.source f (b.line,b.column) b.token := by
  rcases h with ⟨_,_,_,parsed,c,mem,site,edge⟩ | ⟨_,_,⟨src⟩⟩
  · exact ⟨_,.inl ⟨_,_,parsed⟩,c,mem,site,.inl edge⟩
  · obtain ⟨_,read⟩ := src.parsed
    exact ⟨_,.inr ⟨_,read.read rfl⟩,src.binding b⟩

theorem Located.exact_ {b : Bound d f p s} (h : Located initial_ b) :
    Inference.Origins.Tokens.Exact d.map.source (b.line,b.column) b.token := by
  rcases h with src | ⟨_,_,⟨image⟩⟩
  · exact Navigation.InDocument.exact_ src
  · exact image.exact_ b

/-- Any observed definition request selecting a checked local in a
    project or standalone session identifies a lexical path in the
    original buffer, and writes its URI and the complete binder's
    UTF-16 range. The two endpoints are maximal same-spelled tokens.
    This includes the initial request and each finite live prefix. -/
theorem go_to_definition (history : Transcript input out (State.fresh provider initial_) false u xs res v)
    (start : Started initial_) (member : x ∈ xs) (msg : x.message = .request rid Navigation.method params)
    (who : Requested x.server (toJson params) file pos) (read : Navigation.under file.index.doc pos = some use)
    (hit : file.index.uses[file.index.doc.start use]? = some sym) :
    ∃ dest : Target file (file.index.doc.start use) sym, ∃ points : Endpoints file.index.doc use dest.binding.token,
      InSource file.index.doc.map.source dest.fn use.toSite.key dest.binding.token ∧
      Returned (State.answer out rid (toJson points.location)) x.received () x.sent := by
  have seen := history.observed .start _ member
  have doc := seen.session.opened (seen.session.selected who.live).2.1
  obtain ⟨pick,_,at_⟩ := Navigation.selected_use doc read hit
  rw [at_] at hit ⊢
  obtain ⟨dest,src,reply⟩ := definition history start.reviewed member msg who pick (by simp [hit])
  obtain ⟨key,⟨points⟩⟩ := dest.binding.endpoints read at_ src.exact_ doc
  refine ⟨dest,points,?_,?_⟩
  · rw [key]
    exact src.original
  · rwa [points.range doc] at reply

end Projects

end ViveProofs.Diagnostics.Editor
