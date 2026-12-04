-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Entry
import Vive.C.Sync.Source.Execution
import Vive.C.Sync.Source.Replay

/-! Rejoin the actual child frames after a timed tour. The suspended caller sees a successful left worker and a cancelled right worker. Its final load and reference retirements have the source-derived value and restore the original physical table. -/
namespace Vive.C.Sync.Source

open Core.Reference Interleaving
open Segments (span Clock)
open Scheduler (World Activation)
open Runtime (Installed Choices State driver)
open Native (Recipe Keys notes Fresh)
open Joined (Config)
variable {p : Core.Checked} {proc : Ref p} {x : Input} {c : Config} {lib : Installed text} {e : Choices}
  {w : World} {h : State} {cfg : Segments.Options} {admit : Permit}

variable {pl : Plan proc c seed}

theorem Arrived.ended {u : Timer p} (end_ : Arrived u last) (ready : On u x b) :
    (Segments.Head.returned (p := p) true last.left).at (env x) b.left ∧
      (Segments.Head.returned (p := p) false last.right).at (env x) b.right := by
  have l := ready .left
  have r := ready .right
  rw [end_.2.2.1] at l
  rw [end_.2.2.2] at r
  unfold Timer.top at l r
  rw [end_.2.1] at l r
  exact ⟨l,r⟩

theorem Arrived.resume {u : Timer p} (end_ : Arrived u pl.end_) (free : Fresh base x.keys)
    (ready : pl.suspended.at (env x) a) (ok : Matches x c base seed u actors w h) (clk : Clock) (i : Nat) :
    Receipt lib e p cfg x.policy (pl.fork.parked a actors.left actors.right) w h (tick :: span clk i pl.joined.route.length)
      admit (some c.final_) (notes x.keys (Recipe.after_ c)) base := by
  obtain ⟨both,mem,table⟩ := ok
  obtain ⟨l,r⟩ := end_.ended both
  have last : u.phase = .done := end_.1
  rw [last] at table
  obtain ⟨_,remaining,done_⟩ := completed (lib := lib) (e := e) free table
  obtain ⟨_,resumed,cur⟩ := pl.fork.join (cfg := cfg) (d := driver lib e) (i := tick) (permit := admit tick)
    (w := w) (h := h) ready l r
  exact (pl.joined.ret cur mem remaining done_ clk i).step resumed rfl

theorem Gate.launched (at_ : Gate pl lib e x cfg banks w h pre admit a v k)
    (free : Fresh h.words x.keys) (active : c.active seed) (permit : x.policy.admitParallel && admit tick a)
    (tour : Tour c seed (start pl.fork) ticks rs u) (end_ : Arrived u pl.end_) (clk : Clock) (i : Nat) :
    ResultAt lib e proc cfg x.policy banks w h (pre ++ tick :: (ticks ++ jt :: span clk i pl.joined.route.length)) admit
      (some c.final_) (notes x.keys (Recipe.opening seed) ++ (notes x.keys rs ++ notes x.keys (Recipe.after_ c))) := by
  obtain ⟨pre_,own,mem,xmem,log,heap⟩ := at_
  obtain ⟨l,r,w',go_,lr,rr,forkMem⟩ := pl.fork.launch (d := driver lib e) (cfg := cfg) (w := v) (h := k) own permit
  have in_ : Matches x c h.words seed (start pl.fork) ⟨.active l,.active r⟩ w' k :=
    ⟨begins pl.fork lr rr,forkMem.trans xmem,heap⟩
  obtain ⟨b,v',k',work,events,ok⟩ := tour.runs (lib := lib) (e := e) (cfg := cfg) (admit := admit)
    (caller := suspend a pl.fork.site) (site := pl.fork.site) (cut := plainCut) active free.different in_
  have ans := end_.resume (pl := pl) (lib := lib) (e := e) (cfg := cfg) (admit := admit) (tick := jt) free own ok clk i
  have both := ans.prepend work (ok.2.1.trans in_.2.1.symm) events
  exact (both.step (admit := admit) (i := tick) (t := .active a) go_ forkMem).prepend pre_ mem log

end Vive.C.Sync.Source
