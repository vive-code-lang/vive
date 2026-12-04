-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Timer

/-! Both choices in a certified interaction graph resolve at their typed request when the corresponding timer expires. The single-turn relation preserves graph membership. Both physical returns coincide with the last phase and exhausted timers. -/
namespace Vive.C.Sync.Source

open Core.Reference.Interleaving
open Joined (Phase Side Config)
open Native (Recipe)
variable {p : Core.Checked} {nodes : List (Node p)} {cfg : Config} {t : Timer p}

theorem Closed.turn (s : Closed cfg seed last nodes) (mem : t.node ∈ nodes) (side : Side) :
    ∃ v k, side_step cfg seed t.node side = some (v,k) ∧ v ∈ nodes := by
  obtain ⟨v,mem,eq⟩ := Joined.Network.Closed.next s mem side
  obtain ⟨⟨n,k⟩,step,rfl⟩ := Option.map_eq_some'.mp eq
  exact ⟨_,_,step,mem⟩

theorem Closed.call (s : Closed cfg seed last nodes) (mem : t.node ∈ nodes)
    (op : Recipe.forecast cfg seed t.phase side = some (r,phase)) :
    ∃ z, advance (t.top side) r = some z ∧ (t.post side phase z.next.head z.next.length).node ∈ nodes := by
  obtain ⟨v,k,step,hit⟩ := s.turn mem side
  simp only [side_step,op] at step
  obtain ⟨z,eq,rest⟩ := Option.bind_eq_some.mp step
  cases rest
  exact ⟨z,eq,hit⟩

theorem Closed.stopped (s : Closed cfg seed last nodes) (mem : t.node ∈ nodes) (side : Side) :
    (t.top side).stopped = (Recipe.forecast cfg seed t.phase side).isNone := by
  cases op : Recipe.forecast cfg seed t.phase side with
  | none =>
    obtain ⟨v,k,step,_⟩ := s.turn mem side
    simp only [side_step,op] at step
    split at step
    · assumption
    · contradiction
  | some item =>
    obtain ⟨r,phase⟩ := item
    obtain ⟨z,_,_⟩ := s.call mem op
    rw [z.open_]; rfl

theorem Closed.available (s : Closed cfg seed last nodes) (mem : t.node ∈ nodes) (live : t.stopped side = false) :
    ∃ u rs, Action cfg seed t side u rs := by
  cases timer : t.wait_ side with
  | succ k => exact ⟨_,_,.local_ timer⟩
  | zero =>
    have active := s.stopped mem side
    cases op : Recipe.forecast cfg seed t.phase side with
    | none => simp [Timer.stopped,timer,active,op] at live
    | some item =>
      obtain ⟨r,phase⟩ := item
      obtain ⟨z,take,_⟩ := s.call mem op
      exact ⟨_,_,.event timer op take⟩

theorem Action.active (act : Action cfg seed t side u rs) : t.stopped side = false := by
  cases act with
  | local_ count => simp [Timer.stopped,count]
  | @event r phase z count _ _ => rw [Timer.stopped,z.open_]; simp [Segments.Head.stopped]

theorem Action.stays (act : Action cfg seed t side u rs) (s : Closed cfg seed last nodes) (mem : t.node ∈ nodes) :
    u.node ∈ nodes := by
  cases act with
  | local_ _ => exact mem
  | event _ pred op =>
    obtain ⟨z,got,kept⟩ := s.call mem pred
    cases got.symm.trans op
    exact kept

theorem Tour.stays (tour : Tour cfg seed t ticks rs u) (s : Closed cfg seed last nodes) (mem : t.node ∈ nodes) :
    u.node ∈ nodes := by
  induction tour with
  | nil => exact mem
  | next a _ ih => exact ih (a.stays s mem)

def Arrived (t : Timer p) (last : Last) :=
  t.node.phase = .done ∧ t.node.team = last.team p ∧ t.wait_ .left = 0 ∧ t.wait_ .right = 0

theorem Closed.arrived (s : Closed cfg seed last nodes) (mem : t.node ∈ nodes) (done_ : t.done) : Arrived t last := by
  simp only [Timer.done,Timer.stopped,Bool.and_eq_true,beq_iff_eq] at done_
  have stop := (s t.node mem).1
  unfold finished at stop
  split at stop
  · exact ⟨by assumption,stop,done_.1.1,done_.2.1⟩
  · simp only [Timer.top,Team.at] at done_
    simp [done_.1.2,done_.2.2] at stop

end Vive.C.Sync.Source
