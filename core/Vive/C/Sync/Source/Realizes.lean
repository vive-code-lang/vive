-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Supplied
import Vive.C.Sync.Source.Joined
import Vive.C.Sync.Joined.Possible

/-! Every protocol journal with fresh non-null allocations is attained by a hosted source run. The construction chooses allocation replies and launch admission, then expands each ordered primitive interaction into the required private instruction turns. It starts in any supplied world and private banks. -/
namespace Vive.C.Sync.Source

open Core.Reference Interleaving
open Segments (span Clock)
open Scheduler (World Activation)
open Runtime (Installed Choices State driver)
open Native (Recipe Keys notes Fresh)
open Joined (Config)
variable {p : Core.Checked} {proc : Ref p} {x : Input} {c : Config} {lib : Installed text} {e : Choices}
  {w : World} {h : State} {cfg : Segments.Options} {admit : Permit}

def permit (go_ : Bool) : Permit := fun _ _ => go_
def parallel : Core.RunPolicy := {admitParallel := true}

theorem Plan.realizes (pl : Plan proc c seed) (lib : Installed text) (active : c.active seed)
    (story : Joined.Possible c seed h.words xs val) (cfg : Segments.Options) (w : World) (banks : Array System.Row) :
    ∃ alloc : Allocation h.words, ∃ ticks go_,
      ResultAt lib (alloc.supply h) proc cfg parallel banks w h ticks (permit go_) val xs := by
  obtain ⟨out,keys⟩ := story
  cases out with
  | denied =>
    let alloc : Allocation h.words := .denied
    obtain ⟨k,ev,table⟩ := alloc.started lib c seed
    exact ⟨alloc,_,false,pl.direct pl.denied ev table id 0⟩
  | @undone t =>
    let alloc : Allocation h.words := .undone t keys.1.1 keys.1.2
    obtain ⟨k,ev,table⟩ := alloc.started lib c seed
    exact ⟨alloc,_,false,pl.direct pl.undone ev table id 0⟩
  | @refused t k diff =>
    let pair := Keys.mk t k
    let free : Fresh h.words pair := ⟨keys.1.1,keys.2.1,diff⟩
    let alloc := Allocation.acquired pair free keys.1.2 keys.2.2
    obtain ⟨out,ev,table⟩ := alloc.started lib c seed
    obtain ⟨_,_,gate⟩ := pl.arriving (policy := parallel) (cfg := cfg) (w := w)
      (banks := banks) (admit := permit false) ev table id 0
    exact ⟨alloc,_,false,gate.refused (tick := 0) free rfl id 0⟩
  | @launched t k calls diff trail =>
    let pair := Keys.mk t k
    let free : Fresh h.words pair := ⟨keys.1.1,keys.2.1,diff⟩
    let alloc := Allocation.acquired pair free keys.1.2 keys.2.2
    obtain ⟨out,ev,table⟩ := alloc.started lib c seed
    obtain ⟨_,_,gate⟩ := pl.arriving (policy := parallel) (cfg := cfg) (w := w)
      (banks := banks) (admit := permit true) ev table id 0
    obtain ⟨ticks,rs,v,tour,done_,issued⟩ :=
      Closed.replay (t := start pl.fork) (x := pair) pl.closure.transitions pl.closure.first_ trail
    rw [←issued]
    exact ⟨alloc,_,true,gate.launched (tick := 0) (jt := 0) free active rfl tour done_ id 0⟩

end Vive.C.Sync.Source
