-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Endpoints

/-! The checked definition response in a live client session covers the complete, original binding token in UTF-16 units. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Vive.Surface (Token)
open State (Transcript)
open Lean (toJson)

theorem selected_use {i : Index} (doc : i.doc = Document.parse key i.doc.map.source) (read : under i.doc pos = some use)
    (hit : i.uses[i.doc.start use]? = some sym) :
    ∃ pick : Selection i pos sym (i.doc.span (use,use)), pick.token = use ∧ i.doc.start use = pick.source.area.start := by
  have choice : Choice i pos use sym (i.doc.span (use,use)) := .inl ⟨hit,rfl⟩
  obtain ⟨pick⟩ := selected doc ((resolve_iff ..).mpr ⟨use,read,choice⟩)
  have eq : pick.token = use := Option.some.inj (pick.picked.symm.trans read)
  have same := (congrArg (fun d : Document => d.start pick.token) doc).trans pick.source.start
  exact ⟨pick,eq,(congrArg i.doc.start eq.symm).trans same⟩

/-- In any finite transcript of a standalone server, a typed local
    under the requested cursor determines an original lexical binding.
    Both tokens are maximal identifiers of the current buffer. The
    response is its URI and the declaration token's exact range, measured
    in line feeds and UTF-16 code units of the original source prefix. -/
theorem go_to_definition (history : Transcript input out (State.fresh provider none) false u xs res v)
    (member : x ∈ xs) (msg : x.message = .request rid method params) (request : Requested x.server (toJson params) file pos)
    (read : under file.index.doc pos = some use) (hit : file.index.uses[file.index.doc.start use]? = some sym) :
    ∃ dest : Target file (file.index.doc.start use) sym, ∃ endpoints : Endpoints file.index.doc use dest.binding.token,
      InDocument file.index.doc.map.source dest.fn use.toSite.key dest.binding.token ∧
      Returned (State.answer out rid (toJson endpoints.location)) x.received () x.sent := by
  have seen := history.observed .start _ member
  have doc := seen.session.opened (seen.session.selected request.live).2.1
  obtain ⟨pick,_,at_⟩ := selected_use doc read hit
  rw [at_] at hit ⊢
  obtain ⟨dest,src,reply⟩ := buffer_definition history member msg request pick (by simp [hit])
  obtain ⟨key,⟨points⟩⟩ := dest.binding.endpoints read at_ (InDocument.exact_ src) doc
  refine ⟨dest,points,?_,?_⟩
  · rw [key]
    exact src
  · rwa [points.range doc] at reply

end Navigation

end ViveProofs.Diagnostics.Editor
