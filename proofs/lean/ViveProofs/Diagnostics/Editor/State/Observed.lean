-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Transcript

/-! Each actual protocol exchange sees the current source, through successful and failed notifications. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

open Lean (toJson)
open Lean.JsonRpc (Message)

structure Observed (input out : IO.FS.Stream) (x : Exchange) : Prop where
  session : Session out x.server
  received : ∃ u, Returned input.readLspMessage u x.message x.received
  handled : Handles x.server out x.shutdown x.message x.received x.result x.sent

theorem Observed.request (h : Observed input out x) (msg : x.message = .request rid method params) :
    Returned (x.server.respond out rid method params) x.received () x.sent := by
  have what := h.handled
  rw [msg] at what
  exact what.1

theorem Transcript.observed (p : Transcript input out s flag u xs result w) (init : Session out s) :
    ∀ x ∈ xs, Observed input out x := by
  induction p with
  | pause => simp
  | exit read act =>
    intro x mem
    cases List.mem_singleton.mp mem
    exact ⟨init,⟨_,read⟩,act⟩
  | next read act _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨init,⟨_,read⟩,act⟩
    · exact ih (init.dispatch act) x tail

theorem Transcript.ready (p : Transcript input out s flag u xs (.next state stopping) w) (init : Session out s) :
    Session out state := by
  generalize eq : Turn.next state stopping = result at p
  induction p with
  | pause => cases eq; exact init
  | exit => cases eq
  | next read act _ ih => exact ih (init.dispatch act) eq

def shutdownRequest : Message → Bool
  | .request _ method _ => method == "shutdown"
  | _ => false

theorem continuing (h : Handles s out old msg u (.next state flag) v) : flag = (old || shutdownRequest msg) := by
  unfold Handles at h
  split at h
  · cases h.1
  · rcases h with ⟨_,_,eq⟩ | ⟨_,_,_,_,eq⟩ <;> cases eq <;> simp [shutdownRequest]
  · cases h.2; rfl
  · cases h.1
    cases msg <;> simp_all [shutdownRequest]

theorem quitting (h : Handles s out flag msg u (.exit code) v) :
    (∃ params, msg = .notification "exit" params) ∧ code = (if flag then 0 else 1) := by
  unfold Handles at h
  split at h
  · cases h.1; exact ⟨⟨_,rfl⟩,rfl⟩
  · rcases h with ⟨_,_,eq⟩ | ⟨_,_,_,_,eq⟩ <;> cases eq
  · cases h.2
  · cases h.1

def status (flag : Bool) : Turn → Prop
  | .next _ stop => stop = flag
  | .exit code => code = if flag then 0 else 1

theorem Transcript.control (p : Transcript input out s flag u xs result w) :
    status (flag || xs.any (fun x => shutdownRequest x.message)) result := by
  induction p with
  | pause => simp [status]
  | exit read act =>
    obtain ⟨⟨params,rfl⟩,code⟩ := quitting act
    simpa [shutdownRequest,status] using code
  | next read act _ ih =>
    rw [continuing act] at ih
    simpa [Bool.or_assoc] using ih

theorem served (run : Returned (serve provider project) u code v) :
    ∃ input t out w session z xs, Returned IO.getStdin u input t ∧ Returned IO.getStdout t out w ∧
      Returned Vive.Core.Declarations.Session.create w session z ∧
      Transcript input out (fresh ⟨provider,session⟩ project) false z xs (.exit code) v ∧
      (∀ x ∈ xs, Observed input out x) ∧ code = (if xs.any (fun x => shutdownRequest x.message) then 0 else 1) := by
  obtain ⟨input,t,out,w,session,z,xs,si,so,new,events⟩ := serve_iff.mp run
  exact ⟨input,t,out,w,session,z,xs,si,so,new,events,events.observed .start,by simpa [status] using events.control⟩


end State

end ViveProofs.Diagnostics.Editor
