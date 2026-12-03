-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Document
import ViveProofs.Diagnostics.Editor.Broadcast.Announcement

/-! The client-facing diagnostics and versions after an actual editor exchange. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

open Lean (toJson)

/-- All projections refer to the same successfully processed client
    message. In particular, the posted JSON comes from the resulting
    overlay, with the event's text and version in its updated buffer. -/
structure Delivery (x : Exchange) (out : IO.FS.Stream) (method : String) (params : Json) where
  server : Server
  action : Action
  result : x.result = .next server x.shutdown
  actual : Returned (x.server.notify out method params) x.received server x.sent
  event : Event x.server params x.received method action
  buffers : State.current server = action.apply (State.current x.server)
  announced : promised server out action
  session : Session out server
  complete : Complete server
  each : ∀ uri j, present server.published uri j → Authored server uri j

def Failure (x : Exchange) (out : IO.FS.Stream) (method : String) (params : Json) :=
  x.result = .next x.server x.shutdown ∧ ∃ e t, Raised (x.server.notify out method params) x.received e t ∧
    Returned (IO.eprintln e) t () x.sent

theorem emitted_update (seen : Observed input out x) (msg : x.message = .notification method params) (continuing : method ≠ "exit") :
    Nonempty (Delivery x out method (toJson params)) ∨ Failure x out method (toJson params) := by
  have outcome := seen.handled
  rw [msg] at outcome
  simp only [Handles,continuing] at outcome
  rcases outcome with ⟨server,run,reply⟩ | ⟨e,t,fail,send,reply⟩
  · obtain ⟨a,what,effect⟩ := State.notified run
    have next := seen.session.after run
    exact .inl ⟨⟨server,a,reply.symm,run,what,effect,promises what run,next,session next,fun _ _ => produced next⟩⟩
  · exact .inr ⟨reply.symm,_,_,fail,send⟩

theorem Delivery.version (d : Delivery x out method params) (act : d.action = .set k uri ver text) :
    ∃ f, d.server.docs[k]? = some f ∧ buffer f = ⟨uri,ver,Document.parse k text⟩ ∧ emitted d.server out uri ∧
      (Unique d.server f → (notification d.server uri).param.getObjVal? "version" = .ok (toJson ver)) :=
  revision (act ▸ d.event) d.actual

theorem Delivery.cleared (d : Delivery x out "textDocument/didClose" params) (was : entries x.server.published uri ≠ #[])
    (removed : ∀ j, ¬contributed d.server uri j) :
    emitted d.server out uri ∧ (notification d.server uri).param.getObjVal? "diagnostics" = .ok (.arr #[]) :=
  closed d.actual was removed


end Broadcast

end ViveProofs.Diagnostics.Editor
