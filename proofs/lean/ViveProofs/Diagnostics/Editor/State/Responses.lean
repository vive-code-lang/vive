-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Observed
import ViveProofs.Diagnostics.Editor.Reply

/-! The response transmitted for navigation and for successful or rejected versioned edits. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

open Lean (Json toJson)
open Lean.JsonRpc (RequestID Message)
open Returned

def answer (out : IO.FS.Stream) (rid : RequestID) (j : Json) := out.writeLspMessage (.response rid j)
def invalid (out : IO.FS.Stream) (rid : RequestID) (why : String) :=
  out.writeLspMessage (.responseError rid .invalidParams why none)

def queries := ["textDocument/documentSymbol","textDocument/definition","textDocument/hover",
  "textDocument/references","textDocument/signatureHelp"]

def sent (out : IO.FS.Stream) (rid : RequestID) : Except String Json → IO Unit
  | .ok j => answer out rid j
  | .error e => invalid out rid e

theorem respond {s : Server} (direct : method ∈ queries) :
    s.respond out rid method params = sent out rid (s.query method (toJson params)) := by
  simp only [queries,List.mem_cons,List.not_mem_nil,or_false] at direct
  rcases direct with rfl | rfl | rfl | rfl | rfl <;> simp only [Server.respond,sent,answer,invalid] <;> rfl

theorem Observed.query (h : Observed input out x) (msg : x.message = .request rid method params) (direct : method ∈ queries) :
    Returned (sent out rid (x.server.query method (toJson params))) x.received () x.sent := by
  rw [←respond direct]
  exact h.request msg

theorem Raised.bind_iff {get : IO α} {next : α → IO β} :
    Raised (get >>= next) u e v ↔ Raised get u e v ∨ ∃ a t, Returned get u a t ∧ Raised (next a) t e v := by
  change EStateM.bind get next u = .error e v ↔ _
  cases h : get u <;> simp [Raised,Returned,h,EStateM.bind,and_assoc,exists_and_left]

private def editing (s : Server) (out : IO.FS.Stream) (rid : RequestID) (params : Json) :=
  tryCatch (s.bodyEdit params >>= answer out rid) (fun e : IO.Error => invalid out rid e.toString)

private theorem request_edit {s : Server} :
    s.respond out rid "vive/checkBodyEdit" params = editing s out rid (toJson params) := by
  simp only [Server.respond,editing,answer,invalid]
  rfl

/-- Each acknowledged request either delivered the checked edit, sent
    the exact rejection, or reported failure of the transport itself. -/
inductive Edited (s : Server) (out : IO.FS.Stream) (rid : RequestID) (params : Json) (u v : IO.RealWorld) : Prop
  | valid (p : Proposal s params) (checked : Nonempty (Validated p u t)) (fields : Replacement p p.reply)
      (posted : Returned (answer out rid p.reply) t () v)
  | rejected (failure : Raised (s.bodyEdit params) u e t) (posted : Returned (invalid out rid e.toString) t () v)
  | unsent (p : Proposal s params) (checked : Nonempty (Validated p u t))
      (failure : Raised (answer out rid p.reply) t e t') (posted : Returned (invalid out rid e.toString) t' () v)

theorem edit_iff {s : Server} : Returned (s.respond out rid "vive/checkBodyEdit" params) u () v ↔
    Edited s out rid (toJson params) u v := by
  rw [request_edit,editing,catch_iff,then_]
  constructor
  · rintro (⟨_,t,run,send⟩ | ⟨e,t,err,send⟩)
    · obtain ⟨p,valid,rfl⟩ := bodyEdit_iff.mp run
      exact .valid p valid p.fields send
    · rcases Raised.bind_iff.mp err with early | ⟨_,w,run,fail⟩
      · exact .rejected early send
      · obtain ⟨p,valid,rfl⟩ := bodyEdit_iff.mp run
        exact .unsent p valid fail send
  · intro h
    cases h with
    | valid p v _ sent => exact .inl ⟨p.reply,_,bodyEdit_iff.mpr ⟨p,v,rfl⟩,sent⟩
    | rejected fail sent => exact .inr ⟨_,_,Raised.bind_iff.mpr (.inl fail),sent⟩
    | unsent p v fail sent => exact .inr ⟨_,_,Raised.bind_iff.mpr (.inr ⟨_,_,bodyEdit_iff.mpr ⟨p,v,rfl⟩,fail⟩),sent⟩

theorem Observed.edit (h : Observed input out x) (msg : x.message = .request rid "vive/checkBodyEdit" params) :
    Edited x.server out rid (toJson params) x.received x.sent := edit_iff.mp (h.request msg)

theorem Observed.stale (h : Observed input out x) (msg : x.message = .request rid "vive/checkBodyEdit" params)
    (opts : requested (toJson params) = .ok arg) (file : x.server.findDoc arg.uri = .ok f)
    (stale : arg.version? ≠ some f.version) :
    Returned (invalid out rid "source version changed") x.received () x.sent := by
  have send := h.request msg
  rw [request_edit,editing,stale_edit opts file stale] at send
  exact send


end State

end ViveProofs.Diagnostics.Editor
