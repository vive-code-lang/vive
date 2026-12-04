-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Receipt

/-! Execute the certified opening of the source caller. An allocation refusal yields a complete result. Two successful allocations and their clones reach the conditional gate with an exact activation, provider journal and physical heap. The gate is then free to consult the real admission policy. -/
namespace Vive.C.Sync.Source

open Core.Reference Interleaving
open Segments (span Clock)
open Scheduler (World Activation)
open Runtime (Installed Choices State driver)
open Native (Recipe Keys notes Fresh)
open Joined (Config)
variable {p : Core.Checked} {proc : Ref p} {x : Input} {c : Config} {lib : Installed text} {e : Choices}
  {w : World} {h : State} {cfg : Segments.Options} {admit : Permit}

def context (keys : Keys) (policy : Core.RunPolicy) (w : World) : Input := ⟨keys,policy,w.memory⟩

theorem Plan.direct (pl : Plan proc c seed) (path : Answer (root proc) rs out)
    (log : Events lib e h (notes keys rs) k) (end_ : k.words = h.words) (clk : Clock) (i : Nat) :
    ResultAt lib e proc cfg policy banks w h (span clk i path.route.length) admit out (notes keys rs) := by
  let x := context keys policy w
  obtain ⟨a,eq,own⟩ := pl.begins x banks
  unfold ResultAt
  rw [eq]
  exact path.ret own rfl log end_ clk i

def Gate (pl : Plan proc c seed) (lib : Installed text) (e : Choices) (x : Input) (cfg : Segments.Options)
    (banks : Array System.Row) (w : World) (h : State) (ticks : List Nat) (admit : Permit) (a : Activation) (v : World) (k : State) :=
  Hosted.run (driver lib e) p cfg x.policy (startAt proc banks) (w,h) ticks admit = .ok (.active a,v,k) ∧
    pl.suspended.at (env x) a ∧ v.memory = w.memory ∧ v.memory = x.memory ∧
    Events lib e h (notes x.keys (Recipe.opening seed)) k ∧ k.words = Native.initial x.keys c h.words seed

theorem Plan.arriving (pl : Plan proc c seed) (log : Events lib e h (notes keys (Recipe.opening seed)) k)
    (end_ : k.words = Native.initial keys c h.words seed) (clk : Clock) (i : Nat) :
    ∃ a v, Gate pl lib e (context keys policy w) cfg banks w h (span clk i pl.opened.length) admit a v k := by
  let x := context keys policy w
  obtain ⟨a,eq,owned⟩ := pl.begins x banks
  have supplies := Events.supplies (x := x) log
  obtain ⟨t,v,run,mem,cur⟩ := pl.opened.runs (cfg := cfg) (admit := admit) (w := w) supplies owned rfl clk i
  rw [pl.gate] at cur
  obtain ⟨next,rfl,ready⟩ := cur
  exact ⟨next,v,eq ▸ run,ready,mem,mem,log,end_⟩

variable {pl : Plan proc c seed}

theorem Gate.refused (at_ : Gate pl lib e x cfg banks w h pre admit a v k)
    (free : Fresh h.words x.keys) (off : (x.policy.admitParallel && admit tick a) = false) (clk : Clock) (i : Nat) :
    ResultAt lib e proc cfg x.policy banks w h (pre ++ tick :: span clk i pl.refused.route.length) admit (some 0)
      (notes x.keys (Recipe.opening seed) ++ notes x.keys Recipe.closing) := by
  obtain ⟨pre_,own,mem,xmem,log,heap⟩ := at_
  obtain ⟨_,no,after_⟩ := pl.fork.decline (d := driver lib e) (cfg := cfg) (w := v) (h := k) own off
  obtain ⟨_,ret,done_⟩ := declined (lib := lib) (e := e) free heap
  have end_ := pl.refused.ret (cfg := cfg) (admit := admit) after_ xmem ret done_ clk i
  exact (end_.step (admit := admit) (i := tick) (t := .active a) no rfl).prepend pre_ mem log

end Vive.C.Sync.Source
