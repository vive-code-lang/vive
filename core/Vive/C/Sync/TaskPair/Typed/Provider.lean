-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Timers
import Vive.C.Sync.Source.Opening
import Vive.C.Sync.TaskPair.Physical

/-! The creation decision is the provider’s actual reply at the first call. A fresh token supplies both jobs through its two references. Each reached interaction is enabled at the retained table, and its concrete provider reply updates only the phase’s token word. -/
namespace Vive.C.Sync.TaskPair.Typed

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Core.Reference Interleaving
open Core.Reference.Library.Adapter (Payload Symbol Number)
open Source (Input Obj Field Frame Demand Head Cursor field demand demands Ref Actors)
open Runtime (State Installed driver)
open Segments (Clock span)
variable {p : Core.Checked} {c : Config} {z : Bool} {x : Sample z} {r : Ref p}
open Source (Move Play priority index)
variable {tm t : Timer p} {nodes : List (Node (Head p))} {last : Last c z}
open Source (Events)
variable {lib : Installed text} {e : Runtime.Choices} {h k : State}

theorem refusal (choose : Source.choice e h 0 = none) : ∃ k, Events lib e h (notes ids Recipe.denial) k ∧ k.words = h.words := by
  obtain ⟨k,r,eq⟩ := Source.denied (lib := lib) choose
  exact ⟨k,.next r .nil,eq⟩

theorem creation {ids : Keys} (choose : Source.choice e h 0 = some ids.token) (ok : h.words ids.token = none ∧ ids.token ≠ 0) :
    ∃ k, Events lib e h (notes ids opening) k ∧ k.words = scene h.words ids (Phase.start z) := by
  obtain ⟨a,created,wrote⟩ := Source.issued (lib := lib) ok.1 ok.2 choose
  have has : a.words ids.token = some ⟨1,0⟩ := by rw [wrote,Joined.at_put]
  obtain ⟨k,clone,next⟩ := Source.copied (lib := lib) (e := e) has
  refine ⟨k,.next created (.next clone .nil),?_⟩
  rw [scene,next,wrote,Joined.twice,Phase.init_flag]

theorem services (lib : Installed text) : (rules p z).Serves x (scene base x.runtime.keys) lib e := by
  intro phase side q next h at_ state
  change phase.predict side = some (q,next) at at_
  exact Source.receive lib (allocated at_) (state ▸ enabled at_) (state ▸ advances at_)

theorem retirement {ids : Keys} (empty : base ids.token = none) (table : h.words = scene base ids phase) :
    ∃ k, Events lib e h (notes ids retiring) k ∧ k.words = base := by
  apply Source.released (closed empty phase) _ table
  change ∀ n ∈ [Joined.dropped ids.token,Joined.dropped ids.token],Source.late n
  simp [Source.late,Joined.dropped,Atomic.Request.op]

end Vive.C.Sync.TaskPair.Typed
