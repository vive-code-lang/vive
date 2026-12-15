-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Index
import ViveProofs.Diagnostics.Editor.Navigation.Definition

/-! The response sent for a global reference uses the location in its resolved scope. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Lean.Lsp (Location)
open Lean (toJson)
open Navigation (Pos)

/-- Lexical lookup of a global name requires that no receiver call
    or local declaration took precedence. -/
structure Reference (idx : Index) (pos : Pos) (key : String) where
  token : Vive.Surface.Token
  picked : Navigation.under idx.doc pos = some token
  named : idx.referenceToken token (idx.doc.nameAt token).1
  ordinary : idx.methodSites[idx.doc.start token]? = none
  plain : idx.namedSite? token (idx.doc.nameAt token).1 (idx.doc.nameAt token).2 = none
  spelling : (idx.doc.nameAt token).1 = key
  global_ : idx.locals[key]?.bind (Bindings.latest pos) = none
  noAlias : (idx.familyAt pos)[key]? = none

theorem Reference.found (ref : Reference i pos k) (hit : i.globals[k]? = some s) : ∃ range, i.resolve? pos = some (s,range) := by
  let word := (i.doc.nameAt ref.token).1
  have selected : i.tokenScope pos ref.token word ((i.scope pos)[·]?) word = some s := by
    unfold word
    rw [ref.spelling]
    exact Navigation.token_global i pos k ref.global_ ref.noAlias hit
  exact ⟨_,(Navigation.resolve_iff i pos).mpr ⟨_,ref.picked,.inr
    ⟨ref.ordinary,.inr ⟨ref.plain,ref.named,.inl (Navigation.retained i _ selected),rfl⟩⟩⟩⟩

theorem Reference.target {f : OpenFile} (ref : Reference f.index pos k) (site : focus f.index k = some loc) :
    Navigation.location f pos = some loc := by
  obtain ⟨s,read,where_⟩ := Option.bind_eq_some.mp site
  obtain ⟨_,range⟩ := ref.found read
  rw [Navigation.location,range];exact where_

theorem answer (event : State.Observed input out x) (msg : x.message = .request rid Navigation.method params)
    (who : Navigation.Requested x.server (toJson params) f pos) (ref : Reference f.index pos key)
    (site : focus f.index key = some loc) : Returned (State.answer out rid (toJson loc)) x.received () x.sent := by
  have sent := event.query msg (by simp [Navigation.method,State.queries])
  rw [Navigation.query,who.read] at sent
  change Returned (State.answer out rid (toJson (Navigation.location f pos))) x.received () x.sent at sent
  rw [ref.target site] at sent
  exact sent

end Projects.Globals

end ViveProofs.Diagnostics.Editor
