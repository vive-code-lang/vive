-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Clock
import Vive.C.Sync.TaskPair.Typed.Realizes

/-! A hosted task caller terminates exactly when its accepted launch gets the required primary turns. Every actual returned state yields one of the specified cases, with its exact status, result slots, provider effects and restored tables. The characterization also excludes a fault at a completed prefix. -/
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
variable {e : Runtime.Choices} {h k : State} {w : World} {cfg : Segments.Options} {admit : Permit}
variable {pl : PlanAt r c z}
open Segments (middle)
variable {pick : Option UInt64} {arg : UInt64} {clk : Clock} {pol : Core.RunPolicy}

variable (plan : Plan r c) (lib : Installed text) (choose : Source.choice e h 0 = pick) (free : Fresh h.words pick)
include plan lib choose free

theorem Plan.completes (enabled : Timely plan lib e cfg pol banks w h admit arg clk) :
    ∃ n go i, ResultAt lib e p r.body cfg pol banks w h (span clk 0 n) admit arg (c.answer arg pick go) (history arg pick go i) := by
  let pl := plan (zero arg)
  cases pick with
  | none =>
    let x := sample arg none pol w.memory
    obtain ⟨_,log,end_⟩ := refusal (ids := x.keys) (lib := lib) choose
    exact ⟨_,false,0,pl.immediate (x := x) rfl log end_ clk 0⟩
  | some key =>
    let x := sample arg (some key) pol w.memory
    have ok := free key rfl
    obtain ⟨a,v,k,gate⟩ := pl.arriving (x := x) (lib := lib) (w := w) (cfg := cfg) (banks := banks) (admit := admit) rfl choose ok clk
    let m := pl.opened.length
    cases run : pol.admitParallel && admit (clk m) a
    · have out := gate.refused ok.1 run clk (m+1)
      exact ⟨m+(pl.declined.route.length+1),false,0,by rw [middle,Nat.zero_add]; exact out⟩
    · obtain ⟨n,i,end_⟩ := gate.completes ok.1 run (enabled key a v k gate run)
      exact ⟨n,true,i,end_⟩

theorem Plan.criterion : Returns lib e p r.body cfg pol banks w h admit arg clk ↔ Timely plan lib e cfg pol banks w h admit arg clk := by
  refine ⟨timely plan,fun prompt => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,ran,_⟩ := plan.completes lib choose free prompt
  exact ⟨_,_,_,_,_,ran⟩

theorem Plan.fair (order : Source.Fair clk) :
    ∃ n go i, ResultAt lib e p r.body cfg pol banks w h (span clk 0 n) admit arg (c.answer arg pick go) (history arg pick go i) :=
  plan.completes lib choose free (Typed.fair plan order)

theorem Plan.all (ret : Hosted.run (driver lib e) p cfg pol (entry r.body arg banks) (w,h) ticks admit =
    .ok (.returned stop grants bs,after_,last_)) :
    ∃ go i slots,
      stop = .returned (c.answer arg pick go).isSome slots ∧ grants = noGrants ∧ values arg (c.answer arg pick go) slots ∧
      after_.memory = w.memory ∧ Events lib e h (history arg pick go i) last_ ∧ last_.words = h.words := by
  rw [←Segments.interval ticks] at ret
  have returned : Returns lib e p r.body cfg pol banks w h admit arg (Segments.clock ticks) := ⟨_,_,_,_,_,ret⟩
  obtain ⟨n,go,i,slots,_,_,_,ran,mem,staged,log,table⟩ := plan.completes lib choose free (timely plan returned)
  cases Segments.same ret ran
  exact ⟨go,i,slots,rfl,rfl,staged,mem,log,table⟩

end Vive.C.Sync.TaskPair.Typed
