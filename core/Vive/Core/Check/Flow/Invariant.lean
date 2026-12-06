-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.History
import Vive.Core.Check.Flow.Payload

/-! A reconstructed input has a validated expansion using the masks
    it carries. This invariant includes every pending and issued edge. -/
namespace Vive.Core.Check.Flow

open Analysis.Worklist

structure Confirmed (c : Config) (pc : Nat) (state : Payload) : Prop where
  carries : Carries c state
  sends : ∃ edges, Sent c pc (promote c c.code[pc]! state) c.code[pc]! edges

/-- An invariant can use the accepted, indexed payload when the
    source walk sends children. This exposes the checks performed
    at the current instruction, including loan availability. -/
structure IssueInvariant (c : Config) (valid : Nat → Live → Prop) : Prop where
  merge : ∀ {pc a b v}, valid pc a → valid pc b → joinLive c.slots a b = .ok (some v) → valid pc v
  sends : ∀ {pc v xs}, valid pc v.live → Carries c v → Sent c pc (promote c c.code[pc]! v) c.code[pc]! xs →
    ∀ k ∈ xs, valid k.1 k.2.live

private structure Frontier (c : Config) (valid : Nat → Live → Prop) (pending : List Edge) (states : Arrivals) : Prop where
  sent : ∀ e ∈ pending, Carries c e.2 ∧ valid e.1 e.2.live
  recent : ∀ pc v, states pc = some v → Confirmed c pc v ∧ valid pc v.live

private theorem Frontier.start (input : Carries c v ∧ valid pc v.live) : Frontier c valid [(pc,v)] absent :=
  ⟨by simpa,by simp [absent]⟩

private theorem Frontier.move (layout : Layout c) (inv : IssueInvariant c valid)
    (move : Move c a t b u) (ok : Frontier c valid a t) : Frontier c valid b u := by
  cases move with
  | skip => exact ⟨fun k h => ok.sent _ (List.mem_cons_of_mem _ h),ok.recent⟩
  | @issue pc t v next children rest accepted sent =>
    have incoming := ok.sent _ List.mem_cons_self
    have prior (row) (h : prior c t pc = some row) : Shaped c row := by
      obtain ⟨old,seen,rfl⟩ := prior_hit h
      exact (ok.recent _ _ seen).1.carries.shape
    have row := enter_carries layout incoming.1 prior accepted
    have rule : valid pc next.live := by
      rcases entered accepted with ⟨_,rfl⟩ | ⟨_,old,joined⟩
      · exact incoming.2
      obtain ⟨w,found,rfl⟩ := prior_hit old
      exact inv.merge (ok.recent _ _ found).2 incoming.2 joined
    refine ⟨?_,?_⟩
    · intro k h
      rcases List.mem_append.mp ((arrange_perm ..).mem_iff.mp h) with head | tail
      · exact ⟨sent.carries layout (row.promote layout) k head,inv.sends rule row sent k head⟩
      exact ok.sent _ (List.mem_cons_of_mem _ tail)
    intro i value found
    unfold install at found
    split at found
    · rename_i eq
      cases eq
      cases Option.some.inj found
      exact ⟨⟨row,_,sent⟩,rule⟩
    exact ok.recent _ _ found

theorem confirmedWith (inv : IssueInvariant c valid) (init : valid start v.live) (layout : Layout c) (carries : Carries c v)
    (run : Run (visit c summary) [(start,v)] (empty c.code.size) history (.ok out))
    (hit : latest c history pc = some state) : Confirmed c pc state ∧ valid pc state.live := by
  have final := maintain_inputs (Frontier c valid) run (Frontier.start ⟨carries,init⟩) (fun _ _ _ _ => Frontier.move layout inv)
  exact final.recent _ _ hit

theorem confirmed (layout : Layout c) (carries : Carries c v)
    (run : Run (visit c summary) [(start,v)] (empty c.code.size) history (.ok out))
    (hit : latest c history pc = some state) : Confirmed c pc state := by
  have inv : IssueInvariant c (fun _ _ => True) := ⟨fun _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩
  exact (confirmedWith inv trivial layout carries run hit).1

end Vive.Core.Check.Flow

