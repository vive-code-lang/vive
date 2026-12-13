-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Definition
import ViveProofs.Diagnostics.Editor.Navigation.Name

/-! A selected definition determines the reply written to the client. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Lean (toJson)
open State (Session Observed)

theorem Selection.receiver (src : Selection i p s r)
    (selected : (i.methodSites[src.source.area.start]?).isSome) :
    i.methodSites[src.source.area.start]? = some s ∧ src.source.area = r := by
  rcases src.origin with method_ | ⟨unseen,_⟩
  · exact method_
  · simp [unseen] at selected

theorem Selection.lexical (src : Selection i p s r)
    (ordinary : i.methodSites[src.source.area.start]? = none) :
    Vive.Identifier.valid src.token.text ∧ Member i
      (i.memberScope i.doc (i.tokenScope p src.token (name src.source) ((i.scope p)[·]?))
        (name src.source) (i.doc.before src.source.area.end).2) (name src.source) s := by
  rcases src.origin with ⟨method_,_⟩ | ⟨_,valid,member,_⟩
  · rw [method_] at ordinary;contradiction
  · exact ⟨valid,member⟩

theorem written (seen : Observed input out x) (msg : x.message = .request rid method params)
    (who : Requested x.server (toJson params) file pos) (picked : Selection file.index pos sym r) :
    Returned (State.answer out rid (toJson sym.location)) x.received () x.sent := by
  have raw := seen.query msg (by simp [method,State.queries])
  rw [(response_iff seen.session).mpr (.selected who picked)] at raw
  exact raw

end Navigation

end ViveProofs.Diagnostics.Editor
