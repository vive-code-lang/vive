-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Receipt
import Vive.C.Sync.TaskPair.Typed.Provider

/-! At the conditional launch the actual source state contains the originally supplied job and two handles to its cancellation token. If admission declines, both input jobs are recovered and both references are released before the caller returns its input word. -/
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

def sample (n : UInt64) (a : Option UInt64) (policy : Core.RunPolicy) (m : Memory) : Sample (zero n) :=
  ⟨⟨keys n a,policy,m⟩,rfl⟩

def Gate (pl : PlanAt r c z) (lib : Installed text) (e : Runtime.Choices) (x : Sample z) (cfg : Segments.Options)
    (banks : Array System.Row) (w : World) (h : State) (ticks : List Nat) (admit : Permit) (a : Activation) (v : World) (k : State) :=
  Hosted.run (driver lib e) p cfg x.runtime.policy (entry r.body x.arg banks) (w,h) ticks admit = .ok (.active a,v,k) ∧
    pl.suspended.at (env x) a ∧ v.memory = w.memory ∧ v.memory = x.runtime.memory ∧
    Events lib e h (notes x.keys opening) k ∧ k.words = scene h.words x.keys (Phase.start z)

theorem PlanAt.arriving (pl : PlanAt r c z) (mem : w.memory = x.runtime.memory)
    (chosen : Source.choice e h 0 = some x.keys.token) (free : h.words x.keys.token = none ∧ x.keys.token ≠ 0) (clk : Clock) :
    ∃ a v k, Gate pl lib e x cfg banks w h (span clk 0 pl.opened.length) admit a v k := by
  obtain ⟨k,log,table⟩ := creation (z := z) (lib := lib) chosen free
  obtain ⟨a,eq,own⟩ := pl.begins x banks
  obtain ⟨t,v,run,m,cur⟩ := pl.opened.runs (x := x) (cfg := cfg) (admit := admit) (w := w)
    (log.supplies (x := x.runtime)) own mem clk 0
  rw [pl.gate] at cur
  obtain ⟨next,rfl,ready⟩ := cur
  exact ⟨next,v,k,eq ▸ run,ready,m.trans mem.symm,m,log,table⟩

theorem Gate.refused (gate : Gate pl lib e x cfg banks w h pre admit a v k)
    (free : h.words x.keys.token = none) (off : (x.runtime.policy.admitParallel && admit tick a) = false) (clk : Clock) (i : Nat) :
    ResultAt lib e p r.body cfg x.runtime.policy banks w h (pre ++ tick :: span clk i pl.declined.route.length) admit x.arg
      (some x.arg) (notes x.keys (opening ++ retiring)) := by
  obtain ⟨pre_,own,mem,xmem,log,heap⟩ := gate
  obtain ⟨_,no,after_⟩ := pl.fork.decline (d := driver lib e) (cfg := cfg) (w := v) (h := k) own off
  obtain ⟨_,ret,done_⟩ := retirement (lib := lib) (e := e) free heap
  have ans := pl.declined.ret (x := x) (cfg := cfg) (admit := admit) after_ xmem ret done_ clk i
  have same : (some (param z)).map x.keys.env.eval = some x.arg := congrArg some (argument x)
  rw [same] at ans
  exact (Source.Delivered.step (admit := admit) (i := tick) (t := .active a) no rfl ans).prepend pre_ mem log

end Vive.C.Sync.TaskPair.Typed
