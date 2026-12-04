-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Timers

/-! Expand a primitive selection schedule to actual source instruction priorities. Before each selected provider call the indicated worker drains its finite local segment. After the last operation both current segments can finish, with the tagged results recorded in the certificate. -/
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

private theorem issue (ok : Closed last nodes) (mem : t.node ∈ nodes)
    (op : t.phase.predict side = some (q,phase)) :
    ∃ ticks u, Play (rules p z) t ticks [q] u ∧ u.phase = phase ∧ u.node ∈ nodes := by
  let v := t.set side 0
  have active : v.phase.predict side = some (q,phase) := op
  obtain ⟨point,at_,next⟩ := ok.call (t := v) mem active
  have send := (Move.event (rules := rules p z) (t := v) (by simp [v]) active at_).direct
  exact ⟨_,_,(Play.flush t side).append send,rfl,next⟩

private theorem route (ok : Closed last nodes) (mem : t.node ∈ nodes) (ss : List Side) :
    ∃ ticks u, Play (rules p z) t ticks (t.phase.log ss) u ∧ u.phase = t.phase.after_ ss ∧ u.node ∈ nodes := by
  induction ss generalizing t with
  | nil => exact ⟨[],t,.nil,rfl,mem⟩
  | cons s ss ih =>
    cases op : t.phase.predict s with
    | none => simpa [Phase.log,Phase.after_,op,Phase.skip op] using (ih mem)
    | some v =>
      obtain ⟨q,ph⟩ := v
      obtain ⟨ticks,k,one,eq,hit⟩ := issue ok mem op
      obtain ⟨rest,u,tail,final_,member⟩ := ih hit
      have both := one.append tail
      rw [eq] at both final_
      exact ⟨ticks++rest,u,by simpa [Phase.log,op,Phase.advance op] using both,
        by simpa [Phase.after_,Phase.advance op] using final_,member⟩

private theorem finish (ok : Closed last nodes) (mem : t.node ∈ nodes) (end_ : t.phase.finished) :
    ∃ ticks u, Play (rules p z) t ticks [] u ∧ Arrived u last := by
  have left_ := Play.flush (rules := rules p z) t .left
  have right_ := Play.flush (rules := rules p z) (t.set .left 0) .right
  exact ⟨_,_,left_.append right_,end_,Reader.Closed.final_ ok mem end_,rfl,rfl⟩

theorem Closed.replay (ok : Closed last nodes) (mem : t.node ∈ nodes) (ss : List Side) (yes : (t.phase.after_ ss).finished) :
    ∃ ticks u, Play (rules p z) t ticks (t.phase.log ss) u ∧ Arrived u last := by
  obtain ⟨ticks,k,tour,eq,h⟩ := route ok mem ss
  obtain ⟨rest,u,tail,arrived⟩ := finish ok h (eq ▸ yes)
  exact ⟨ticks++rest,u,by simpa using tour.append tail,arrived⟩

theorem PlanAt.replay (pl : PlanAt r c z) (tries : Nat) :
    ∃ ticks u, Play (rules p z) (begin_ z pl.fork) ticks (reactions z tries) u ∧ Arrived u pl.last := by
  obtain ⟨done_,log⟩ := Phase.realization z tries
  rw [←log]
  exact Closed.replay pl.closure.transitions pl.closure.first_ (Phase.choose z tries) done_

end Vive.C.Sync.TaskPair.Typed
