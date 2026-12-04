-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Graph

/-! The paired graph is a forward simulation of the concrete C scheduler at every finite sequence of atomic interaction turns. For an active source configuration the physical heap is exactly the one associated with the predicted phase. The reply journal therefore agrees with the source handshake, including all failed comparisons and clear reads. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Program)
open Joined (Phase Config Side)
variable {x : Keys} {c : Config} {h : Atomic.Heap} {p : Program}
  (ready : Holds p n) (checked : Atomic.Checked text) (active : c.active seed) (diff : x.token ≠ x.count)

abbrev scene (x : Keys) (c : Config) (h : Atomic.Heap) (seed : UInt64) (n : Node) := (x.pair c).scene h seed n.phase
abbrev turns (x : Keys) (c : Config) (seed : UInt64) (n : Node) := Joined.trace (x.pair c) seed n.phase

include ready checked active diff

theorem runEdge {a b : Node} (next_ : edge p c seed a side = some b) :
    b.phase = Joined.nextPhase a.phase side ∧
      visit p n text (a.team.map x) (scene x c h seed a) side =
        some ⟨b.team.map x,turns x c seed a [side],scene x c h seed b⟩ := by
  have spec := Recipe.predicts x a.phase side (c := c) (seed := seed)
  unfold edge at next_
  cases req : Recipe.forecast c seed a.phase side <;> simp only [req] at spec next_
  · have no : Joined.predict (x.pair c) seed a.phase side = none := spec.symm
    by_cases done_ : endpoint (a.team.at side) <;> simp [done_] at next_
    subst b
    exact ⟨(Joined.skip no).symm,by simp [visit,done_,turns,Joined.trace,no]⟩
  · rename_i turn
    obtain ⟨r,stage⟩ := turn
    obtain ⟨v,posted,rfl⟩ := Option.map_eq_some'.mp next_
    have pred : Joined.predict (x.pair c) seed a.phase side = some (r.note x,stage) := spec.symm
    have ans := Joined.forecast (p := x.pair c) (h := h) active diff pred
    have delivered := sent ready posted checked (no_alloc req) ans
    have notdone : endpoint (a.team.at side) = false := by
      cases sel : a.team.at side <;> rw [sel] at posted <;> first | rfl | contradiction
    refine ⟨(Joined.next pred).symm,?_⟩
    simp [visit,notdone,scene,delivered,turns,Joined.trace,pred,Pair.next]

theorem Closed.run {a : Node} (s : Closed p c seed vs) (t : a ∈ vs) (order : List Side) :
    ∃ b ∈ vs, b.phase = Joined.after_ a.phase order ∧
      schedule p n text (a.team.map x) (scene x c h seed a) order =
        some ⟨b.team.map x,turns x c seed a order,scene x c h seed b⟩ := by
  induction order generalizing a with
  | nil => exact ⟨a,t,rfl,rfl⟩
  | cons side order ih =>
    obtain ⟨b,member,step_⟩ := s.next t side
    obtain ⟨jump,here⟩ := runEdge (h := h) ready checked active diff step_
    obtain ⟨v,end_,target,ret⟩ := ih member
    refine ⟨v,end_,by simpa [Joined.after_,jump] using target,?_⟩
    simp only [schedule,here,bind,Option.bind,ret,pure]
    simp [Run.prepend,turns,Joined.trace,jump]

theorem Closure.starts (s : Closure p c seed start_) (order : List Side) :
    ∃ v, Finished v ∧ v.phase = Joined.after_ .entry order ∧
      schedule p n text (start_.map x) ((x.pair c).scene h seed .entry) order =
        some ⟨v.team.map x,Joined.trace (x.pair c) seed .entry order,scene x c h seed v⟩ := by
  obtain ⟨b,mem,eq,ret⟩ := Closed.run (h := h) ready checked active diff s.transitions s.first_ order
  exact ⟨b,(s.transitions _ mem).1,eq,ret⟩

end Vive.C.Sync.Native
