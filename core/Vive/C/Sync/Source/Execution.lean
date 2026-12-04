-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Play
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

private theorem services : (rulesFor p c seed).Serves x ((x.keys.pair c).scene base seed) lib e := by
  intro phase side r ph h call table
  have pred := (Recipe.predicts (c := c) (seed := seed) x.keys phase side).symm
  change Recipe.forecast c seed phase side = _ at call
  rw [call] at pred
  exact respond enabled diff (pair := x.keys.pair c) pred table

theorem Action.visited (act : Action c seed tm (tm.choose (priority i)) t rs) (ok : Matches x c base seed tm actors w h) :
    ∃ (b : Actors) (v : World) (k : State), Hosted.step (driver lib e) p cfg x.policy i (w,h) (actors.park caller site cut) permit = .ok (b.park caller site cut,v,k) ∧
      Events lib e h (notes x.keys rs) k ∧ Matches x c base seed t b v k :=
  Move.visited (services enabled diff) act ok

theorem Tour.runs (tour : Tour c seed tm ticks rs t) (ok : Matches x c base seed tm actors w h) :
    ∃ (b : Actors) (v : World) (k : State), Hosted.run (driver lib e) p cfg x.policy (actors.park caller site cut) (w,h) ticks admit = .ok (b.park caller site cut,v,k) ∧
      Events lib e h (notes x.keys rs) k ∧ Matches x c base seed t b v k :=
  Play.runs (services enabled diff) tour ok

end Vive.C.Sync.Source
