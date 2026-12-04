-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Session

/-! Successful dispatch determines the request, notification or caught error that produced the next state. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

open Lean (toJson)
open Lean.JsonRpc (Message)
open Returned
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

def Raised (x : IO α) (u : IO.RealWorld) (e : IO.Error) (v : IO.RealWorld) := x u = .error e v

theorem catch_iff {x : IO α} {h : IO.Error → IO α} : Returned (tryCatch x h) u b v ↔
    Returned x u b v ∨ ∃ e w, Raised x u e w ∧ Returned (h e) w b v := by
  change EStateM.tryCatch x h u = .ok b v ↔ _
  cases r : x u <;> simp [EStateM.tryCatch,r,Returned,Raised,and_assoc,exists_and_left] <;> rfl

@[simp] theorem raised_map {x : IO α} (f : α → β) : Raised (x >>= fun a => pure (f a)) u e v ↔ Raised x u e v := by
  change EStateM.bind x (fun a => pure (f a)) u = .error e v ↔ _
  cases r : x u <;> simp [EStateM.bind,r,Raised] <;> (intro bad; cases bad)

theorem returned_map {x : IO α} (f : α → β) :
    Returned (x >>= fun a => pure (f a)) u b v ↔ ∃ a, Returned x u a v ∧ f a = b := by
  rw [then_]
  constructor
  · rintro ⟨a,w,ok,next⟩
    obtain ⟨rfl,rfl⟩ := given.mp next
    exact ⟨a,ok,rfl⟩
  · rintro ⟨a,ok,rfl⟩
    exact ⟨a,_,ok,rfl⟩

theorem unit {x : IO Unit} : Returned (x >>= fun _ => pure a) u b v ↔ Returned x u () v ∧ a = b := by
  rw [returned_map]
  exact ⟨fun ⟨(),h⟩ => h,fun h => ⟨(),h⟩⟩

def Handles (s : Server) (out : IO.FS.Stream) (shutdown : Bool) (msg : Message)
    (u : IO.RealWorld) (reply : Turn) (v : IO.RealWorld) : Prop :=
  match msg with
  | .notification "exit" _ => Turn.exit (if shutdown then 0 else 1) = reply ∧ u = v
  | .notification method params =>
    (∃ next, Returned (s.notify out method (toJson params)) u next v ∧ Turn.next next shutdown = reply) ∨
    (∃ e t, Raised (s.notify out method (toJson params)) u e t ∧
      Returned (IO.eprintln e) t () v ∧ Turn.next s shutdown = reply)
  | .request id method params =>
    Returned (s.respond out id method params) u () v ∧ Turn.next s (shutdown || method == "shutdown") = reply
  | _ => Turn.next s shutdown = reply ∧ u = v

theorem dispatch_iff {s : Server} :
    Returned (s.dispatch out shutdown msg) u reply v ↔ Handles s out shutdown msg u reply v := by
  unfold Server.dispatch Handles
  split
  · exact given
  · simp only [bind_pure,pure_bind,catch_iff,raised_map,unit]
    rw [returned_map]
  · exact unit
  · cases msg <;> simp_all

theorem Handles.advances (h : Handles s out shutdown msg u (.next next flag) v) :
    s = next ∨ ∃ tag params, Returned (s.notify out tag params) u next v := by
  unfold Handles at h
  split at h
  · cases h.1
  · rcases h with ⟨_,run,eq⟩ | ⟨_,_,_,_,eq⟩
    · cases eq; exact .inr ⟨_,_,run⟩
    · cases eq; exact .inl rfl
  · cases h.2; exact .inl rfl
  · cases h.1; exact .inl rfl

theorem Session.dispatch (trace : Session out s) (h : Handles s out shutdown msg u (.next next flag) v) :
    Session out next := by
  rcases h.advances with rfl | ⟨_,_,run⟩
  · exact trace
  · exact trace.after run


end State

end ViveProofs.Diagnostics.Editor
