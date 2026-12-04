-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Signal
import Vive.C.Sync.Source.Fair

/-! The finite criterion for source progress is the number of even priorities after launch. Before the signal the left worker needs its private countdown and one provider call. Once that requirement has been met, the pair finishes regardless of the remaining priorities. A finite schedule that falls short admits an exact replay with the caller still suspended. -/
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
open Segments (span_more)

def Enough (t : Timer p) (clk : Clock) (i : Nat) :=
  ∃ n, (needed t).Sublist ((span clk i n).map priority)

theorem enough (fair : Source.Fair clk) (t : Timer p) (i : Nat) : Enough t clk i := by
  obtain ⟨n,hit⟩ := fair.supplies (needed t) i
  exact ⟨n,by simpa [Joined.selection,span] using hit⟩

theorem enough_quiet (q : t.phase ≠ .waiting) : Enough t clk i := by
  exact ⟨0,by simp [needed,q]⟩

private theorem one (ok : Closed last nodes) (mem : t.node ∈ nodes) (w : t.phase = .waiting) (tick : Nat) (xs : List Side) :
    ∃ u rs, Move (rules p z) t (t.choose (priority tick)) u rs ∧ u.node ∈ nodes ∧
      ((needed t).Sublist (priority tick :: xs) ↔ (needed u).Sublist xs) := by
  have chosen := ok.choose (side := priority tick) mem w
  obtain ⟨u,rs,act⟩ := ok.available mem (ok.both mem w (t.choose (priority tick)))
  refine ⟨u,rs,act,stays act ok mem,?_⟩
  rw [chosen] at act
  rw [needed_step w act,Joined.sublist]

private theorem finish (ok : Closed last nodes) (mem : t.node ∈ nodes)
    (cover : (needed t).Sublist ((span clk i n).map priority)) : Finished t last clk i := by
  induction n generalizing t i with
  | zero =>
    have empty : needed t = [] := List.sublist_nil.mp cover
    exact ok.settled t mem (fun m => (waiting.mpr m) empty) clk i
  | succ n ih =>
    by_cases w : t.phase = .waiting
    · obtain ⟨u,rs,act,hit,iff_⟩ := one ok mem w (clk i) ((span clk (i+1) n).map priority)
      obtain ⟨m,more,v,tail,end_⟩ := ih hit (iff_.mp cover)
      exact ⟨m+1,rs++more,v,.next act tail,end_⟩
    · exact ok.settled t mem w clk i

theorem Closed.finished (ok : Closed last nodes) (mem : t.node ∈ nodes) (cover : Enough t clk i) :
    Finished t last clk i := finish ok mem cover.choose_spec

private theorem stalled (off : ¬ (needed t).Sublist xs) : t.phase = .waiting := by
  by_cases h : t.phase = Phase.waiting
  · exact h
  · simp [needed,h] at off

theorem Closed.delayed (ok : Closed last nodes) (mem : t.node ∈ nodes) (off : ¬ (needed t).Sublist (ticks.map priority)) :
    ∃ u rs, Play (rules p z) t ticks rs u ∧ u.phase = .waiting := by
  induction ticks generalizing t with
  | nil => exact ⟨_,_,.nil,stalled off⟩
  | cons tick ticks ih =>
    obtain ⟨v,rs,act,hit,iff_⟩ := one ok mem (stalled off) tick (ticks.map priority)
    obtain ⟨u,more,tail,same⟩ := ih hit (off ∘ iff_.mpr)
    exact ⟨u,rs++more,.next act tail,same⟩

theorem PlanAt.runs (pl : PlanAt r c z) (sched : Enough (begin_ z pl.fork) clk i) :
    ∃ n tries u, Play (rules p z) (begin_ z pl.fork) (span clk i n) (reactions z tries) u ∧ Arrived u pl.last := by
  obtain ⟨n,rs,u,tour,ret⟩ := Closed.finished pl.closure.transitions pl.closure.first_ sched
  obtain ⟨k,eq⟩ := complete tour ret.1
  have exact_ : rs = reactions z k := by cases z <;> exact eq
  exact ⟨n,k,u,exact_ ▸ tour,ret⟩

end Vive.C.Sync.TaskPair.Typed
