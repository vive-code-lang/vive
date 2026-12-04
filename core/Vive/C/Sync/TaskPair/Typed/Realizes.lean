-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Join
import Vive.C.Sync.TaskPair.Typed.Replay
import Vive.C.Sync.Source.Realizes

/-! For a supplied token allocation and any chosen launch outcome, construct a concrete hosted execution with exactly the chosen finite number of clear polls. The source request is the real first allocator call, and the instruction priorities expand the selected primitive order. -/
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
open Source (Permit Events)
open Scheduler (World Activation)
variable {lib : Installed text} {e : Runtime.Choices} {h k : State} {w : World} {cfg : Segments.Options} {admit : Permit}
variable {pl : PlanAt r c z}
open Source (permit parallel)

variable {pick : Option UInt64}

theorem Plan.realizes (plan : Plan r c) (lib : Installed text) (choose : Source.choice e h 0 = pick)
    (free : Fresh h.words pick) (arg : UInt64) (started : Bool) (i : Nat) :
    ∃ ticks, ResultAt lib e p r.body cfg parallel banks w h ticks (permit started)
      arg (c.answer arg pick started) (history arg pick started i) := by
  let pl := plan (zero arg)
  cases pick with
  | none =>
    let x := sample arg none parallel w.memory
    obtain ⟨k,log,end_⟩ := refusal (ids := x.keys) (lib := lib) choose
    exact ⟨_,pl.immediate (x := x) rfl log end_ id 0⟩
  | some key =>
    let x := sample arg (some key) parallel w.memory
    have ok := free key rfl
    obtain ⟨a,v,k,gate⟩ := pl.arriving (x := x) (lib := lib) (w := w) (cfg := cfg) (banks := banks) (admit := permit started) rfl choose ok id
    cases started
    · exact ⟨_,gate.refused (tick := 0) ok.1 rfl id 0⟩
    · obtain ⟨ticks,u,tour,end_⟩ := pl.replay i
      exact ⟨_,gate.launched (tick := 0) (jt := 0) ok.1 rfl tour end_ id 0⟩

end Vive.C.Sync.TaskPair.Typed
