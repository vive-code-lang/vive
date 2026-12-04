-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Generated.Plan

/-! Run the actual emitted worker under any finite sequence of primitive selections. Every available selection issues the predicted call with its exact operands, returns the predicted reply through the adapter and preserves membership in the checked paired graph. -/
namespace Vive.C.Sync.TaskPair.Generated

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Callback.Workers (Program Mode Return concrete)
open Native (TestHead LiveHead TestPair LivePair Branch Cursor Run Descriptor Holds)
open Atomic (Heap)
variable {p : Program} {x : Keys} {h : Heap}
variable {v : Node TestHead} {nodes : List (Node TestHead)} (lib : Atomic.Checked text) (fit : Holds p n)
    (ok : (reader p).Closed last nodes)

abbrev team (x : Keys) (v : Node TestHead) := (pair v.team).map x

theorem at_ (t : Team TestHead) : (pair t).at s = t.at s := by cases s <;> rfl

theorem put (t : Team TestHead) : (pair t).put s u = pair (t.put s u) := by cases s <;> rfl

include lib fit ok

private theorem turn (mem : v ∈ nodes) (side : Side) :
    ∃ k ∈ nodes, k.phase = v.phase.next side ∧
      Native.visit p n text (team x v) (scene h x v.phase) side =
        some ⟨team x k,notes x ((v.phase.predict side).map Prod.fst).toList,scene h x k.phase⟩ := by
  have finished : Native.endpoint (v.team.at side) = (v.phase.predict side).isNone := ok.end_ mem side
  cases pred : v.phase.predict side with
  | none =>
    refine ⟨v,mem,(Phase.skip pred).symm,?_⟩
    simp [Native.visit,team,at_,finished,pred,notes]
  | some next =>
    obtain ⟨r,ph⟩ := next
    obtain ⟨a,d,supplied,hit⟩ := ok.call mem pred
    obtain ⟨head,posted,eq⟩ := Option.map_eq_some'.mp supplied
    cases eq
    have delivered := Native.sent (x := x) fit posted lib (allocated (any := none) pred) (advances (h := h) pred)
    refine ⟨_,hit,(Phase.advance pred).symm,?_⟩
    simp [Native.visit,team,at_,finished,pred,delivered,Native.Pair.next,put,notes]

theorem rounds (mem : v ∈ nodes) (ss : List Side) :
    ∃ k ∈ nodes, k.phase = v.phase.after_ ss ∧
      Native.schedule p n text (team x v) (scene h x v.phase) ss =
        some ⟨team x k,notes x (v.phase.log ss),scene h x k.phase⟩ := by
  induction ss generalizing v with
  | nil => exact ⟨v,mem,rfl,rfl⟩
  | cons s ss ih =>
    obtain ⟨u,here,pred,first_⟩ := turn (x := x) (h := h) lib fit ok mem s
    obtain ⟨k,last,eq,rest⟩ := ih here
    refine ⟨k,last,by simpa [Phase.after_,pred] using eq,?_⟩
    simp only [Native.schedule,first_,bind,Option.bind,rest,pure]
    simp [Run.prepend,notes,Phase.log,pred]

end Vive.C.Sync.TaskPair.Generated
