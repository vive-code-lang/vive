-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Dispatch

/-! Exact finite client transcripts and resumption at any subsequent protocol read. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

open Returned
open Lean.Order
open Lean.JsonRpc (Message)
open scoped Vive.Analysis.IOOrder

structure Exchange where
  server : Server
  shutdown : Bool
  message : Message
  received : IO.RealWorld
  result : Turn
  sent : IO.RealWorld

/-- Consecutive reads and dispatches, ending at an exit or before
    the next client read. The latter describes arbitrary finite prefixes. -/
inductive Transcript (input out : IO.FS.Stream) :
    Server → Bool → IO.RealWorld → List Exchange → Turn → IO.RealWorld → Prop
  | pause : Transcript input out s flag u [] (.next s flag) u
  | exit (read : Returned input.readLspMessage u m t) (act : Handles s out flag m t (.exit code) v) :
      Transcript input out s flag u [⟨s,flag,m,t,.exit code,v⟩] (.exit code) v
  | next (read : Returned input.readLspMessage u m t) (act : Handles s out flag m t (.next next stopping) w)
      (rest : Transcript input out next stopping w tail result v) :
      Transcript input out s flag u (⟨s,flag,m,t,.next next stopping,w⟩ :: tail) result v

private theorem complete (input out : IO.FS.Stream) :
    ∀ s flag u code v, Returned (listen input out s flag) u code v →
      ∃ xs, Transcript input out s flag u xs (.exit code) v := by
  let goal (s : Server) (flag : Bool) (k : IO UInt32) := ∀ u code v, Returned k u code v →
    ∃ xs, Transcript input out s flag u xs (.exit code) v
  apply listen.fixpoint_induct input out (fun k => ∀ s flag, goal s flag (k s flag))
  · apply admissible_pi_apply (fun s (k : Bool → IO UInt32) => ∀ flag, goal s flag (k flag))
    intro s
    apply admissible_pi_apply (goal s)
    intro flag
    exact Vive.Analysis.IOOrder.success _
  intro k ih s flag u code v h
  obtain ⟨m,t,read,rest⟩ := then_.mp h
  obtain ⟨reply,w,send,rest⟩ := then_.mp rest
  have act := dispatch_iff.mp send
  cases reply with
  | exit z =>
    obtain ⟨rfl,rfl⟩ := given.mp rest
    exact ⟨_,.exit read act⟩
  | next s' stop =>
    obtain ⟨xs,history⟩ := ih _ _ _ _ _ rest
    exact ⟨_,.next read act history⟩

private theorem bind_at {x : IO α} {k : α → IO β} (run : Returned x u a t) :
    Returned (x >>= k) u b v ↔ Returned (k a) t b v := by
  change EStateM.bind x k u = .ok b v ↔ _
  unfold EStateM.bind
  rw [show x u = .ok a t from run]
  rfl

def resumesAt (input out : IO.FS.Stream) (w : IO.RealWorld) (code : UInt32) (v : IO.RealWorld) : Turn → Prop
  | .exit n => n = code ∧ w = v
  | .next state stopping => Returned (listen input out state stopping) w code v

theorem Transcript.resumes (p : Transcript input out s flag u history result w) :
    Returned (listen input out s flag) u code v ↔ resumesAt input out w code v result := by
  induction p with
  | pause => rfl
  | exit read act => rw [listen,bind_at read,bind_at (dispatch_iff.mpr act)];exact given
  | next read act _ ih => rw [listen,bind_at read,bind_at (dispatch_iff.mpr act)];exact ih

theorem listen_iff : Returned (listen input out s flag) u code v ↔ ∃ xs, Transcript input out s flag u xs (.exit code) v :=
  ⟨complete input out s flag u code v,fun ⟨_,h⟩ => h.resumes.mpr ⟨rfl,rfl⟩⟩

theorem serve_iff : Returned (serve provider project) u code v ↔
    ∃ input t out w session z xs, Returned IO.getStdin u input t ∧ Returned IO.getStdout t out w ∧
      Returned Vive.Core.Declarations.Session.create w session z ∧
      Transcript input out (fresh ⟨provider,session⟩ project) false z xs (.exit code) v := by
  simp only [serve,then_,listen_iff,fresh]
  constructor
  · rintro ⟨input,t,si,out,w,so,session,z,new,xs,run⟩
    exact ⟨input,t,out,w,session,z,xs,si,so,new,run⟩
  · rintro ⟨input,t,out,w,session,z,xs,si,so,new,run⟩
    exact ⟨input,t,si,out,w,so,session,z,new,xs,run⟩


end State

end ViveProofs.Diagnostics.Editor
