-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Gate

/-! Lift a timed schedule into the issued source join. The actual parent remains suspended and the two child frames retain their checked heads. When both actors return, the caller resumes once with the selected tagged outputs, releases both handles and preserves the initial reference memory. -/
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

abbrev Active (x : Sample z) (base : Atomic.Heap) (t : Timer p) := (rules p z).Records x (scene base x.keys) t

def During (pl : PlanAt r c z) (lib : Installed text) (e : Runtime.Choices) (x : Sample z)
    (cfg : Segments.Options) (banks : Array System.Row) (w : World) (h : State) (admit : Permit)
    (ticks : List Nat) (a : Activation) (actors : Actors) (v : World) (k : State) (t : Timer p) (rs : List Recipe) :=
  Hosted.run (driver lib e) p cfg x.runtime.policy (entry r.body x.arg banks) (w,h) ticks admit =
      .ok (pl.fork.parked a actors.left actors.right,v,k) ∧
    pl.suspended.at (env x) a ∧ v.memory = w.memory ∧ Events lib e h (notes x.keys (opening++rs)) k ∧ Active x h.words t actors v k

theorem Gate.participates (gate : Gate pl lib e x cfg banks w h pre admit a v k)
    (permit : x.runtime.policy.admitParallel && admit tick a)
    (tour : Play (rules p z) (begin_ z pl.fork) ticks rs u) :
    ∃ b v' k', During pl lib e x cfg banks w h admit (pre ++ tick :: ticks) a b v' k' u rs := by
  obtain ⟨pre_,own,mem,xmem,log,heap⟩ := gate
  obtain ⟨l,r,w',go_,lr,rr,forkMem⟩ := pl.fork.launch (d := driver lib e) (cfg := cfg) (w := v) (h := k) own permit
  have in_ : Active x h.words (begin_ z pl.fork) ⟨.active l,.active r⟩ w' k :=
    ⟨begins pl.fork lr rr,forkMem.trans xmem,heap⟩
  obtain ⟨b,v',k',work,events,ok⟩ := tour.runs (cfg := cfg) (admit := admit) (caller := suspend a pl.fork.site)
    (site := pl.fork.site) (cut := plainCut) (services (e := e) lib) in_
  refine ⟨b,v',k',Segments.followed pre_ ?_,own,ok.2.1.trans (xmem.symm.trans mem),log.append events,ok⟩
  have start_ : Hosted.step (driver lib e) p cfg x.runtime.policy tick (v,k) (.active a) (admit tick) =
      .ok (pl.fork.parked a (.active l) (.active r),w',k) := go_
  rw [Hosted.run,start_]
  exact work

theorem Arrived.ended (end_ : Arrived t last) (ready : Source.On t x.runtime b) :
    (Segments.Head.returned (p := p) true last.left).at (env x) b.left ∧
      (Segments.Head.returned (p := p) true last.right).at (env x) b.right := by
  have l := ready .left
  have r := ready .right
  rw [end_.2.2.1] at l
  rw [end_.2.2.2] at r
  unfold Source.Timer.top at l r
  rw [end_.2.1] at l r
  exact ⟨l,r⟩

theorem During.resume (during : During pl lib e x cfg banks w h admit ticks a b v k t rs)
    (available : h.words x.keys.token = none) (done_ : Arrived t pl.last) (clk : Clock) (i : Nat) :
    ResultAt lib e p r.body cfg x.runtime.policy banks w h (ticks ++ jt :: span clk i pl.joined.route.length) admit x.arg
      (some (c.result x.arg)) (notes x.keys (opening ++ rs ++ retiring)) := by
  obtain ⟨run,own,mem,events,both,ready,table⟩ := during
  obtain ⟨l,r⟩ := done_.ended (x := x) both
  obtain ⟨_,remaining,end_⟩ := retirement (lib := lib) (e := e) available table
  obtain ⟨_,merge,cur⟩ := pl.fork.join (cfg := cfg) (d := driver lib e) (i := jt) (permit := admit jt) (w := v) (h := k) own l r
  have tail := pl.joined.ret (x := x) (cfg := cfg) (admit := admit) cur ready remaining end_ clk i
  have eq : (some (total c z)).map x.keys.env.eval = some (c.result x.arg) := congrArg some (total_eq x)
  rw [eq] at tail
  have suffix := Source.Delivered.step (admit := admit) merge rfl tail
  have out := suffix.prepend run mem events
  simpa only [notes,List.map_append] using out

theorem Gate.launched (gate : Gate pl lib e x cfg banks w h pre admit a v k)
    (free : h.words x.keys.token = none) (permit : x.runtime.policy.admitParallel && admit tick a)
    (tour : Play (rules p z) (begin_ z pl.fork) ticks rs u) (end_ : Arrived u pl.last) (clk : Clock) (i : Nat) :
    ResultAt lib e p r.body cfg x.runtime.policy banks w h ((pre ++ tick :: ticks) ++ jt :: span clk i pl.joined.route.length) admit
      x.arg (some (c.result x.arg)) (notes x.keys (opening ++ rs ++ retiring)) := by
  obtain ⟨_,_,_,parked⟩ := gate.participates permit tour
  exact parked.resume free end_ clk i

end Vive.C.Sync.TaskPair.Typed
