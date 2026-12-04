-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Actors
import Vive.C.Sync.Source.Provider

/-! Execute a clocked two-worker path against the actual hosted scheduler. Each model supplies a symbolic reader and a physical table for each phase. A local turn advances one checked instruction; a primitive call uses the required concrete provider reply. The resulting journal lists every operation in scheduler order. -/
namespace Vive.C.Sync.Source

open Core.Reference Interleaving
open Scheduler (World)
open Runtime (Installed Choices State driver)
open Native (Recipe notes)
open Joined (Config)
variable {p : Core.Checked} {lib : Installed text} {e : Choices} {R : Rules β p Stage} {x : β} {tm t : Timer p Stage} {table : Stage → Atomic.Heap} {w : World} {h : State}

def Rules.Records (R : Rules β p Stage) (x : β) (table : Stage → Atomic.Heap) (t : Timer p Stage) (actors : Actors) (w : World) (h : State) :=
  On t (R.sample x) actors ∧ w.memory = (R.sample x).memory ∧ h.words = table t.phase

def Rules.Serves (R : Rules β p Stage) (x : β) (table : Stage → Atomic.Heap) (lib : Installed text) (e : Choices) :=
  ∀ {ph side r ph'} (h : State), R.predict ph side = some (r,ph') → h.words = table ph →
    ∃ k, Received lib e h (r.note (R.sample x).keys) k ∧ k.words = table ph'

variable (serves : R.Serves x table lib e)
include serves

private theorem turn (act : Move R tm side t rs) (ok : R.Records x table tm actors w h) :
    ∃ next v k, Hosted.step (driver lib e) p cfg (R.sample x).policy i (w,h) (actors.at side) permit = .ok (next,v,k) ∧
      Events lib e h (notes (R.sample x).keys rs) k ∧ R.Records x table t (actors.put side next) v k := by
  obtain ⟨live,mem,before⟩ := ok
  have here := live side
  cases act with
  | local_ timer =>
    rw [timer] at here
    obtain ⟨u,v,got,m,after_⟩ := Segments.Delay.take (d := driver lib e) (h := h) (cfg := cfg) (tick := i) (permit := permit) here mem
    exact ⟨u,v,h,got,.nil,live.set after_,m,before⟩
  | @event r phase z timer call _ =>
    rw [timer] at here
    obtain ⟨k,one,physical⟩ := serves h call before
    obtain ⟨a,b,same,reply,after_⟩ := z.replies _ (x := x) (cfg := cfg) (permit := permit) here mem (one.provides (x := R.sample x))
    exact ⟨.active b,w,k,by rw [same]; exact reply,.next one .nil,live.post after_,mem,physical⟩

theorem Move.visited (act : Move R tm (tm.choose (priority i)) t rs) (ok : R.Records x table tm actors w h) :
    ∃ (b : Actors) (v : World) (k : State), Hosted.step (driver lib e) p cfg (R.sample x).policy i (w,h) (actors.park caller site cut) permit = .ok (b.park caller site cut,v,k) ∧
      Events lib e h (notes (R.sample x).keys rs) k ∧ R.Records x table t b v k := by
  obtain ⟨u,v,k,got,rest⟩ := turn (lib := lib) (e := e) (cfg := cfg) (i := i/2) (permit := permit) serves act ok
  exact ⟨_,v,k,ok.1.step (tm.selecting act.active) rfl got,rest⟩

theorem Play.runs (tour : Play R tm ticks rs t) (ok : R.Records x table tm actors w h) :
    ∃ (b : Actors) (v : World) (k : State), Hosted.run (driver lib e) p cfg (R.sample x).policy (actors.park caller site cut) (w,h) ticks admit = .ok (b.park caller site cut,v,k) ∧
      Events lib e h (notes (R.sample x).keys rs) k ∧ R.Records x table t b v k := by
  induction tour generalizing actors w h with
  | nil => exact ⟨_,_,_,rfl,.nil,ok⟩
  | @next _ tick _ _ _ _ _ step_ _ ih =>
    obtain ⟨_,_,_,ran,one,now⟩ := step_.visited (cfg := cfg) (lib := lib) (e := e) (permit := admit tick)
      (caller := caller) (site := site) (cut := cut) serves ok
    obtain ⟨b,v,k,last,events,same⟩ := ih now
    refine ⟨b,v,k,?_,?_,same⟩
    · simp only [Hosted.run,ran,bind,Except.bind]; exact last
    · simpa [notes] using one.append events

end Vive.C.Sync.Source
