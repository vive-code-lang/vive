-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Actors
import Vive.C.Sync.Source.Ready

/-! Lift every abstract timed turn to an actual hosted step. A private turn preserves the physical tables. At a primitive the phase determines the physical reply, which is delivered to the exact checked call. Concatenation preserves the entire journal and places the next scene in the actual host. -/
namespace Vive.C.Sync.Source

open Core.Reference Interleaving
open Scheduler (World)
open Runtime (Installed Choices State driver)
open Native (Recipe notes)
open Joined (Config)
variable {p : Core.Checked} {lib : Installed text} {e : Choices} {x : Input} {tm t : Timer p} {c : Config} {w : World} {h : State}

def Matches (x : Input) (c : Config) (base : Atomic.Heap) (seed : UInt64) (t : Timer p) (actors : Actors) (w : World) (h : State) :=
  On t x actors ∧ w.memory = x.memory ∧ h.words = (x.keys.pair c).scene base seed t.phase

variable (enabled : c.active seed) (diff : x.keys.token ≠ x.keys.count)
include enabled diff

private theorem turn (act : Action c seed tm side t rs) (ok : Matches x c base seed tm actors w h) :
    ∃ next v k, Hosted.step (driver lib e) p cfg x.policy i (w,h) (actors.at side) permit = .ok (next,v,k) ∧
      Events lib e h (notes x.keys rs) k ∧ Matches x c base seed t (actors.put side next) v k := by
  obtain ⟨live,mem,table⟩ := ok
  have here := live side
  cases act with
  | local_ timer =>
    rw [timer] at here
    obtain ⟨u,v,got,m,after_⟩ := Segments.Delay.take (d := driver lib e) (h := h) (cfg := cfg) (tick := i) (permit := permit) here mem
    exact ⟨u,v,h,got,.nil,live.set after_,m,table⟩
  | @event r phase z timer call _ =>
    rw [timer] at here
    have pred := (Recipe.predicts (c := c) (seed := seed) x.keys tm.phase side).symm
    rw [call] at pred
    obtain ⟨k,one,physical⟩ := respond (lib := lib) (e := e) enabled diff (pair := x.keys.pair c) pred table
    obtain ⟨a,b,same,reply,after_⟩ := z.replies _ (cfg := cfg) (permit := permit) here mem one.provides
    exact ⟨.active b,w,k,by rw [same]; exact reply,.next one .nil,live.post after_,mem,physical⟩

theorem Action.visited (act : Action c seed tm (tm.choose (priority i)) t rs) (ok : Matches x c base seed tm actors w h) :
    ∃ (b : Actors) (v : World) (k : State), Hosted.step (driver lib e) p cfg x.policy i (w,h) (actors.park caller site cut) permit = .ok (b.park caller site cut,v,k) ∧
      Events lib e h (notes x.keys rs) k ∧ Matches x c base seed t b v k := by
  obtain ⟨u,v,k,got,rest⟩ := turn (lib := lib) (e := e) (cfg := cfg) (i := i/2) (permit := permit) enabled diff act ok
  exact ⟨_,v,k,ok.1.step (tm.selecting act.active) rfl got,rest⟩

theorem Tour.runs (tour : Tour c seed tm ticks rs t) (ok : Matches x c base seed tm actors w h) :
    ∃ (b : Actors) (v : World) (k : State), Hosted.run (driver lib e) p cfg x.policy (actors.park caller site cut) (w,h) ticks admit = .ok (b.park caller site cut,v,k) ∧
      Events lib e h (notes x.keys rs) k ∧ Matches x c base seed t b v k := by
  induction tour generalizing actors w h with
  | nil => exact ⟨_,_,_,rfl,.nil,ok⟩
  | @next _ tick _ _ _ _ _ step_ _ ih =>
    obtain ⟨_,_,_,ran,one,now⟩ := step_.visited (cfg := cfg) (lib := lib) (e := e) (permit := admit tick)
      (caller := caller) (site := site) (cut := cut) enabled diff ok
    obtain ⟨b,v,k,last,events,same⟩ := ih now
    refine ⟨b,v,k,?_,?_,same⟩
    · simp only [Hosted.run,ran,bind,Except.bind]; exact last
    · simpa [notes] using one.append events

end Vive.C.Sync.Source
