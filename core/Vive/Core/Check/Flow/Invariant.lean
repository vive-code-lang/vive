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

private structure Frontier (c : Config) (pending : List Edge) (states : Arrivals) : Prop where
  sent : ∀ e ∈ pending, Carries c e.2
  recent : ∀ pc v, states pc = some v → Confirmed c pc v

private theorem Frontier.start (input : Carries c v) : Frontier c [(pc,v)] absent :=
  ⟨by simpa,by simp [absent]⟩

private theorem Frontier.move (layout : Layout c)
    (move : Move c a t b u) (ok : Frontier c a t) : Frontier c b u := by
  cases move with
  | skip => exact ⟨fun k h => ok.sent _ (List.mem_cons_of_mem _ h),ok.recent⟩
  | @issue pc t v next children rest accepted sent =>
    have incoming := ok.sent _ List.mem_cons_self
    have prior (row) (h : prior c t pc = some row) : Shaped c row := by
      obtain ⟨old,seen,rfl⟩ := prior_hit h
      exact (ok.recent _ _ seen).carries.shape
    have row := enter_carries layout incoming prior accepted
    refine ⟨?_,?_⟩
    · intro k h
      rcases List.mem_append.mp h with head | tail
      · exact sent.carries layout (row.promote layout) k head
      exact ok.sent _ (List.mem_cons_of_mem _ tail)
    intro i value found
    unfold install at found
    split at found
    · rename_i eq
      cases eq
      cases Option.some.inj found
      exact ⟨row,_,sent⟩
    exact ok.recent _ _ found

theorem confirmed (layout : Layout c) (carries : Carries c v)
    (run : Run (visit c summary) [(start,v)] (empty c.code.size) history (.ok out))
    (hit : latest c history pc = some state) : Confirmed c pc state := by
  have final := maintain_inputs (Frontier c) run (Frontier.start carries) (fun _ _ _ _ => Frontier.move layout)
  exact final.recent _ _ hit

end Vive.Core.Check.Flow
