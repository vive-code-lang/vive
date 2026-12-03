-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Routing
import Vive.Core.Reference.Interleaving.Host

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Task Activation World)
open Scheduling (Side turn)

/-- Both ends of the visit at its actual address within the tree.
    Two launches of the same symbol retain separate histories. -/
structure Stamp where
  path : List Side
  before : Task
  after : Task
  entry : World
  exit : World

def stamp (addr : List Side) (tick : Nat) (s t : Task) (v w : World) : Stamp :=
  match s,t with
  | .joining _ _ _ l r,.joining _ _ _ l' r' =>
    match turn tick l r with
    | .child .left => stamp (addr ++ [.left]) (tick/2) l l' v w
    | .child .right => stamp (addr ++ [.right]) (tick/2) r r' v w
    | _ => ⟨addr,s,t,v,w⟩
  | _,_ => ⟨addr,s,t,v,w⟩

/-- The policy may vary at individual gates and providers may wait. -/
inductive Active (p : Checked) : Activation → World → Task → World → Prop where
  | ran (ok : Scheduler.active p cfg policy a w = .ok (next,v)) : Active p a w next v
  | supplied (ok : Interleaving.Hosted.Activity driver p cfg policy a w old next v host) : Active p a w next v

def joined (a : Activation) (site : Parallel.Site) (l : Bool) (left : Slots) (r : Bool) (right : Slots)
    (grants : Standard.Local) (banks : Array System.Row) : Activation :=
  let slots := restoreArgs (restoreArgs a.frame.slots site.left.slots left) site.right.slots right
  {a with frame := ⟨a.frame.proc,site.continuation l r,slots⟩,held := grants,banks}

abbrev completed (a : Activation) (site : Parallel.Site) (cut : Standard.Cut)
    (l : Bool) (xs : Slots) (lc : Standard.Local) (lb : Array System.Row)
    (r : Bool) (ys : Slots) (rc : Standard.Local) (rb : Array System.Row) :=
  Task.joining a site cut (.returned (.returned l xs) lc lb) (.returned (.returned r ys) rc rb)

inductive Direct (p : Checked) : Task → World → Task → World → Prop where
  | frame (ok : Active p a w t v) : Direct p (.active a) w t v
  | idle : Direct p (.returned stop hs bs) w (.returned stop hs bs) w
  | merge (ok : Scheduler.rejoin c lc rc = .ok held) : Direct p (completed a site c l xs lc lb r ys rc rb) w
      (.active (joined a site l xs r ys held bs)) w
  | faultL : Direct p (.joining a site c (.returned (.fault msg) hs bs) r) w (.returned (.fault msg) hs bs) w
  | faultR : Direct p (.joining a site c l (.returned (.fault msg) hs bs)) w (.returned (.fault msg) hs bs) w

/-- Select one subtree and preserve its exact visit. -/
inductive Visit (p : Checked) : List Side → Task → Stamp → Task → Prop where
  | direct (ok : Direct p s w t v) : Visit p path s ⟨path,s,t,w,v⟩ t
  | left (sub : Visit p (path ++ [.left]) l item l') : Visit p path (.joining a site c l r) item (.joining a site c l' r)
  | right (sub : Visit p (path ++ [.right]) r item r') : Visit p path (.joining a site c l r) item (.joining a site c l r')

/-- A chronological sequence of projected visits. Adjacent worlds
    may differ when a sibling executed between two such visits. -/
inductive Portion (p : Checked) (path : List Side) : Task → List Stamp → Task → Prop where
  | nil : Portion p path s [] s
  | cons (step : Visit p path s item t) (tail : Portion p path t rest u) : Portion p path s (item::rest) u

end Vive.Compiler.Correspondence.Tasks.History
