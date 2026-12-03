-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Resolve
import ViveProofs.Diagnostics.Editor.State.Responses

/-! A successful definition request returns the location chosen from the live source at the client cursor. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Lean (Json toJson)
open Lean.Lsp (TextDocumentIdentifier Location)
open State (Session Observed)

def method := "textDocument/definition"

def request (s : Server) (params : Json) : Except String (OpenFile × Pos) := do
  let id ← params.getObjValAs? TextDocumentIdentifier "textDocument"
  let f ← s.findDoc id.uri
  let pos ← params.getObjValAs? Pos "position"
  return (f,pos)

structure Requested (s : Server) (params : Json) (f : OpenFile) (pos : Pos) where
  identifier : TextDocumentIdentifier
  uri : params.getObjValAs? TextDocumentIdentifier "textDocument" = .ok identifier
  live : s.findDoc identifier.uri = .ok f
  cursor : params.getObjValAs? Pos "position" = .ok pos

theorem requested (h : request s params = .ok (f,p)) : Nonempty (Requested s params f p) := by
  unfold request at h
  cases id_ : params.getObjValAs? TextDocumentIdentifier "textDocument" <;> simp [id_,bind,Except.bind,pure,Except.pure,Except.map] at h
  rename_i id
  cases found : s.findDoc id.uri <;> simp [found,Except.map] at h
  cases cursor : params.getObjValAs? Pos "position" <;> simp [cursor,Except.map] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨⟨id,id_,found,cursor⟩⟩

def location (f : OpenFile) (pos : Pos) := (f.index.resolve? pos).bind (·.1.location)

theorem query (s : Server) (params : Json) :
    s.query method params = (request s params).map (fun (f,p) => toJson (location f p)) := by
  unfold Server.query method request
  cases id_ : params.getObjValAs? TextDocumentIdentifier "textDocument" <;> simp [id_,bind,Except.bind,pure,Except.pure,Except.map]
  rename_i id
  cases found : s.findDoc id.uri <;> simp [found,Except.map]
  rename_i f
  cases cursor : params.getObjValAs? Pos "position" <;> simp [cursor,Except.map]
  rename_i p
  cases hit : f.index.resolve? p with
  | none => simp [location,hit];rfl
  | some pair => cases pair; simp [location,hit]

inductive Response (s : Server) (params : Json) : Except String Json → Prop
  | invalid (why : request s params = .error e) : Response s params (.error e)
  | absent (who : Requested s params f p) (none_ : f.index.resolve? p = none) : Response s params (.ok .null)
  | selected (who : Requested s params f p) (picked : Selection f.index p sym r) :
      Response s params (.ok (toJson sym.location))

theorem response (session : Session out s) (params : Json) : Response s params (s.query method params) := by
  rw [query]
  cases req : request s params with
  | error e => exact .invalid req
  | ok pair =>
    obtain ⟨f,p⟩ := pair
    obtain ⟨who⟩ := requested req
    have opened := session.opened (session.selected who.live).2.1
    change Response s params (.ok (toJson (location f p)))
    cases hit : f.index.resolve? p with
    | none => simp only [location,hit,Option.bind_none]; exact .absent who hit
    | some pair =>
      obtain ⟨sym,r⟩ := pair
      simp only [location,hit,Option.bind_some]
      obtain ⟨picked⟩ := selected opened hit
      exact .selected who picked

theorem Requested.read (h : Requested s params f p) : request s params = .ok (f,p) := by
  simp [request,h.uri,h.live,h.cursor,bind,Except.bind,pure,Except.pure]

theorem response_iff (session : Session out s) : s.query method params = reply ↔ Response s params reply := by
  refine ⟨fun h => h ▸ response session _,?_⟩
  intro h
  rw [query]
  cases h with
  | invalid err => rw [err];rfl
  | absent who miss => rw [who.read];simp [location,miss,Except.map];rfl
  | selected who picked =>
    have parsed := session.opened (session.selected who.live).2.1
    have hit := (selected_iff parsed).mpr ⟨picked⟩
    rw [who.read]
    simp [location,hit,Except.map]

theorem location_fields (loc : Location) : (toJson loc).getObjVal? "uri" = .ok (toJson loc.uri) ∧
    (toJson loc).getObjVal? "range" = .ok (toJson loc.range) := by
  let fields := [("uri",toJson loc.uri),("range",toJson loc.range)]
  have json : toJson loc = Json.mkObj fields := by cases loc; rfl
  rw [json,Wire.Object.field (by simp [fields]),Wire.Object.field (by simp [fields])]
  simp [fields]

/-- The actual stream reply of a definition request, from the open
    UTF-16 cursor to its checked destination or an empty response. -/
theorem definition (h : Observed input out x) (msg : x.message = .request rid method params) :
    ∃ reply, Response x.server (toJson params) reply ∧ Returned (State.sent out rid reply) x.received () x.sent :=
  ⟨_,response h.session _,h.query msg (by simp [method,State.queries])⟩


end Navigation

end ViveProofs.Diagnostics.Editor
