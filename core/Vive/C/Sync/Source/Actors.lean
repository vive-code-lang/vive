-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Moves

/-! Relate the two abstract timers to the two actual scheduler children. Their countdown proofs are stable under intervening turns by a peer. A selected live child advances at its own priority, and the suspended caller keeps the unselected task. -/
namespace Vive.C.Sync.Source

open Core.Reference Interleaving
open Segments (Thread Ready)
open Joined (Side)
variable {p : Core.Checked} {t : Timer p Stage} {x : Input}

structure Actors where
  left : Thread
  right : Thread

def Actors.at (a : Actors) (s : Side) := match s with | .left => a.left | .right => a.right
def Actors.put (a : Actors) (s : Side) (task : Thread) :=
  match s with | .left => {a with left := task} | .right => {a with right := task}

def Actors.park (a : Actors) (caller : Scheduler.Activation) (site : Core.Parallel.Site) (cut : Standard.Cut) :=
  Scheduler.Task.joining caller site cut a.left a.right

def On (t : Timer p Stage) (x : Input) (a : Actors) := ∀ s, Ready (t.top s) (env x) (t.wait_ s) (a.at s)

inductive Form : Bool → Thread → Prop
  | live : Form false (.active a)
  | ended : Form true (.returned (.returned tag slots) noGrants bs)

theorem On.form (live : On t x a) (s : Side) : Form (t.stopped s) (a.at s) := by
  have r := live s
  unfold Timer.stopped
  cases count : t.wait_ s <;> rw [count] at r
  · cases head : t.top s <;> rw [head] at r
    · obtain ⟨_,eq,_⟩ := r; rw [eq]; exact .live
    · obtain ⟨_,eq⟩ := r; rw [eq]; exact .ended
  · obtain ⟨_,eq,_⟩ := r; rw [eq]; exact .live

private def choose (l r : Bool) (i : Nat) := if l then Side.right else if r then .left else priority i

private theorem route (l : Form b left) (r : Form c right) (select_ : choose b c i = side) (active : (b && c) = false)
    (go : Hosted.step d p cfg pol (i/2) state ((Actors.mk left right).at side) permit = .ok (next,after_)) :
    Hosted.step d p cfg pol i state ((Actors.mk left right).park caller site cut) permit =
      .ok (((Actors.mk left right).put side next).park caller site cut,after_) := by
  subst side
  cases l <;> cases r <;> try contradiction
  all_goals
    by_cases even : i % 2 = 0 <;>
      simp [choose,priority,even,Actors.at,Actors.park,Actors.put,Hosted.step,Scheduler.visit,bind,Except.bind,pure,Except.pure] at go ⊢ <;>
      simp only [go]

theorem On.step (live : On t x actors) (more : t.done = false) (select_ : t.choose (priority i) = side)
    (go : Hosted.step d p cfg pol (i/2) state (actors.at side) permit = .ok (next,after_)) :
    Hosted.step d p cfg pol i state (actors.park caller site cut) permit =
      .ok ((actors.put side next).park caller site cut,after_) :=
  route (live.form .left) (live.form .right) select_ more go

theorem On.set (live : On t x actors) (own : Ready (t.top s) (env x) k next) :
    On (t.set s k) x (actors.put s next) := by
  intro side
  cases s <;> cases side <;> first | exact own | exact live .left | exact live .right

theorem On.post (live : On t x actors) (own : Ready head (env x) k next) :
    On (t.post s phase head k) x (actors.put s next) := by
  intro side
  cases s <;> cases side <;> first | exact own | exact live .left | exact live .right

theorem begins {c : Cursor p} (f : Fork c) (l : f.first.at (env x) left) (r : f.second.at (env x) right) :
    On (start f) x ⟨.active left,.active right⟩ := by
  intro side
  cases side
  · exact (pathLeft f).sound _ _ l
  · exact (pathRight f).sound _ _ r

end Vive.C.Sync.Source
