-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Plan
import Vive.C.Sync.Source.Play

/-! Use the shared two-actor scheduler with the cancellation phases of the task pair. The verified graph supplies a resolved next native request for each live head. A countdown covers the private instructions between interaction endpoints. The two completed actors deliver their checked tagged slots. -/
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

abbrev Timer (p : Core.Checked) := Source.Timer p Phase

def rules (p : Core.Checked) (z : Bool) : Source.Rules (Sample z) p Phase := ⟨Sample.runtime,sourceReader z p,Phase.predict⟩

def begin_ (z : Bool) {c : Cursor p} (f : Fork c) : Timer p :=
  ⟨start z (team z f),fun s => match s with | .left => (pathLeft z f).length | .right => (pathRight z f).length⟩

theorem begins {c : Cursor p} (f : Fork c) (l : f.first.at (env x) left) (r : f.second.at (env x) right) :
    Source.On (begin_ z f) x.runtime ⟨.active left,.active right⟩ := by
  intro side
  cases side
  · exact (pathLeft z f).sound x _ l
  · exact (pathRight z f).sound x _ r

variable {t : Timer p} {nodes : List (Node (Head p))} {last : Last c z} {side : Side}

abbrev Closed (last : Last c z) (nodes : List (Node (Head p))) := (reader z p).Closed (last.team p) nodes

def Arrived (t : Timer p) (last : Last c z) :=
  t.phase.finished ∧ t.node.team = last.team p ∧ t.wait_ .left = 0 ∧ t.wait_ .right = 0

theorem Closed.arrived (s : Closed last nodes) (mem : t.node ∈ nodes) (done_ : t.done) : Arrived t last := by
  simp only [Source.Timer.done,Source.Timer.stopped,Bool.and_eq_true,beq_iff_eq] at done_
  have h := Reader.Closed.returned s mem
  change ((t.top .left).stopped && (t.top .right).stopped) = t.phase.finished at h
  have finished : t.phase.finished := by rw [←h,done_.1.2,done_.2.2]; rfl
  exact ⟨finished,Reader.Closed.final_ s mem finished,done_.1.1,done_.2.1⟩

theorem Closed.stopped (s : Closed last nodes) (mem : t.node ∈ nodes) (side : Side) :
    (t.top side).stopped = (t.phase.predict side).isNone := Reader.Closed.end_ s mem side

theorem Closed.call (s : Closed last nodes) (mem : t.node ∈ nodes) (op : t.phase.predict side = some (q,phase)) :
    ∃ issued, advance z (t.top side) q = some issued ∧ (t.post side phase issued.next.head issued.next.length).node ∈ nodes := by
  obtain ⟨_,_,out,here⟩ := Reader.Closed.call s mem op
  obtain ⟨point,got,eq⟩ := Option.map_eq_some'.mp out
  cases eq
  exact ⟨point,got,here⟩

theorem Closed.available (s : Closed last nodes) (mem : t.node ∈ nodes) (live : t.stopped side = false) :
    ∃ u rs, Move (rules p z) t side u rs := by
  cases time : t.wait_ side with
  | succ k => exact ⟨_,_,.local_ time⟩
  | zero =>
    have active := s.stopped mem side
    cases op : t.phase.predict side with
    | none => simp [Source.Timer.stopped,time,active,op] at live
    | some item =>
      obtain ⟨q,phase⟩ := item
      obtain ⟨point,take,_⟩ := s.call mem op
      exact ⟨_,_,.event time op take⟩

theorem stays (act : Move (rules p z) t side u rs) (s : Closed last nodes) (mem : t.node ∈ nodes) : u.node ∈ nodes := by
  cases act with
  | local_ _ => exact mem
  | event _ pred op =>
    obtain ⟨_,got,kept⟩ := s.call mem pred
    cases got.symm.trans op
    exact kept

theorem complete (journey : Play (rules p z) t ticks rs u) (stop : u.phase.finished) :
    ∃ n, rs = Phase.reaction n t.phase := by
  induction journey with
  | nil =>
    rename_i t
    cases phase : t.phase <;> simp [phase,Phase.finished,Phase.reaction] at *
  | next step rest ih =>
    obtain ⟨n,log⟩ := ih stop
    rw [log]
    cases step with
    | local_ => exact ⟨n,rfl⟩
    | event _ pred _ => exact Phase.prepend pred n

end Vive.C.Sync.TaskPair.Typed
