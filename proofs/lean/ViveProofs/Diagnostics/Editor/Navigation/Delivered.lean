-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Definition
import ViveProofs.Diagnostics.Editor.Navigation.Scalar
import ViveProofs.Diagnostics.Editor.Navigation.Name

/-! The actual reply for a checked scalar use includes its binding token, URI and source range. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Lean (toJson)
open State (Session Observed)

theorem Selection.typed (src : Selection i p s r) (tracked : (i.uses[src.source.area.start]?).isSome) :
    lookup src.source.area.start s i ∧ src.source.area = r := by
  rcases src.origin with typed | ⟨unseen,_⟩
  · exact typed
  · simp [unseen] at tracked

theorem Selection.receiver (src : Selection i p s r) (untracked : i.uses[src.source.area.start]? = none)
    (selected : (i.methodSites[src.source.area.start]?).isSome) :
    i.methodSites[src.source.area.start]? = some s ∧ src.source.area = r := by
  rcases src.origin with ⟨known,_⟩ | ⟨_,method_ | ⟨unseen,_⟩⟩
  · rw [known] at untracked;contradiction
  · exact method_
  · simp [unseen] at selected

theorem Selection.lexical (src : Selection i p s r) (untracked : i.uses[src.source.area.start]? = none)
    (ordinary : i.methodSites[src.source.area.start]? = none) :
    Vive.Identifier.valid src.token.text ∧ Member i
      (i.memberScope i.doc (i.tokenScope p src.token (name src.source) ((i.scope p)[·]?))
        (name src.source) (i.doc.before src.source.area.end).2) (name src.source) s := by
  rcases src.origin with ⟨known,_⟩ | ⟨_,⟨method_,_⟩ | ⟨_,valid,member,_⟩⟩
  · rw [known] at untracked;contradiction
  · rw [method_] at ordinary;contradiction
  · exact ⟨valid,member⟩

theorem written (seen : Observed input out x) (msg : x.message = .request rid method params)
    (who : Requested x.server (toJson params) file pos) (picked : Selection file.index pos sym r) :
    Returned (State.answer out rid (toJson sym.location)) x.received () x.sent := by
  have raw := seen.query msg (by simp [method,State.queries])
  rw [(response_iff seen.session).mpr (.selected who picked)] at raw
  exact raw

/-- For a checked scalar use, the reply for a definition contains
    the source token of the binding in the solver's final origin map. -/
theorem scalar_definition (seen : Observed input out x) (msg : x.message = .request rid method params)
    (who : Requested x.server (toJson params) file pos) (picked : Selection file.index pos sym r)
    (loaded : Returned (surface d g provider tab) u file.index v)
    (tracked : (file.index.uses[picked.source.area.start]?).isSome) :
    ∃ prog fn, Returned (provider.admit g tab) u prog v ∧ owned prog fn ∧
      ∃ b : Bound d fn picked.source.area.start sym,
        Returned (State.answer out rid (toJson (d.atToken b.token))) x.received () x.sent := by
  obtain ⟨prog,load,fn,root_,⟨b⟩⟩ := producer loaded (picked.typed tracked).1
  have raw := written seen msg who picked
  rw [b.target] at raw
  exact ⟨prog,fn,load,root_,b,raw⟩

theorem Bound.location {b : Bound d fn at_ s} (actual : d = Document.parse path text)
    (src : Position.Spelling text b.token) :
    (toJson s.location).getObjVal? "uri" = .ok (toJson d.uri) ∧
    (toJson s.location).getObjVal? "range" = .ok (toJson src.area) := by
  have fields := location_fields (d.atToken b.token)
  have area : d.span (b.token,b.token) = src.area :=
    (congrArg (fun doc => Document.span doc (b.token,b.token)) actual).trans src.span
  rw [b.target]
  exact ⟨fields.1,fields.2.trans (by simp [Document.atToken,area])⟩


end Navigation

end ViveProofs.Diagnostics.Editor
