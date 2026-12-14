-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Roundtrip
import Vive.Core.Reference.Library.WordMap.Disjoint.Plan.State

/-! Allocation of scratch precedes duplicate detection. Only then do
    tickets and values get storage. Every refusal retains the input. -/
namespace Vive.Core.Reference.Library.WordMap.Disjoint
open Adapter

inductive Outcome where
  | scratch | conflict | tickets | values | accepted
  deriving DecidableEq

structure Request (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] where
  r : Input K
  mem : Memory

variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]
namespace Request
variable (x : Request K)

def reserve (m) := Reference.request x.r.policy m x.r.n
def first := x.reserve x.mem
def plan : Plan.Request K := ⟨x.r,x.first.2.owners,{x.first.2 with owners:=x.first.2.owners+1}⟩
def stop := x.r.stop 0 x.r.n
def second := x.reserve x.plan.mem
def third := x.reserve x.second.2
def outcome : Outcome :=
  if x.first.1 then
    if x.stop=x.r.n then
      if x.second.1 then (if x.third.1 then .accepted else .values)
      else .tickets
    else .conflict
  else .scratch
def undo (m : Memory) : Memory := {m with held:=m.held-x.r.n}
def free (m : Memory) : Memory := {x.undo m with released:=m.released.push x.plan.id}
def memory : Outcome → Memory
  | .scratch => x.first.2
  | .conflict => x.free x.plan.mem
  | .tickets => x.free x.second.2
  | .values => x.free (x.undo x.third.2)
  | .accepted => x.free x.third.2

def args : Slots := #[some x.r.map,some x.r.view,none,none]
def batch := x.r.split x.r.n
def split : Slots := #[none,some x.r.view,some x.batch.held,some x.batch.resultStore]
def work := x.r.work 0 x.r.n
def result : Call :=
  let ok := x.outcome==.accepted
  ⟨x.args,x.mem,x.r.policy,x.work+x.r.n,ok,if ok then x.split else x.args,x.memory x.outcome⟩

theorem scratch : x.first.1=(x.outcome != .scratch) := by
  unfold outcome;split <;> rename_i h
  · rw [h]
    repeat' split
    all_goals rfl
  · simp [h]
theorem conflict (ok : x.outcome≠.scratch) : (x.stop==x.r.n)=(x.outcome != .conflict) := by
  have a : x.first.1 := by rw [x.scratch];exact bne_iff_ne.mpr ok
  unfold outcome;rw [if_pos a];split <;> rename_i h
  · simp only [beq_iff_eq.mpr h]
    repeat' split
    all_goals rfl
  · simp [h]
theorem tickets (a : x.outcome≠.scratch) (b : x.outcome≠.conflict) :
    x.second.1=(x.outcome != .tickets) := by
  have c : x.first.1 := by rw [x.scratch];exact bne_iff_ne.mpr a
  have d : x.stop=x.r.n := beq_iff_eq.mp ((x.conflict a).trans (bne_iff_ne.mpr b))
  unfold outcome;rw [if_pos c,if_pos d];split <;> rename_i h
  · rw [h];split <;> rfl
  · simp [h]
theorem values (a : x.outcome≠.scratch) (b : x.outcome≠.conflict) (c : x.outcome≠.tickets) :
    x.third.1=(x.outcome != .values) := by
  have f : x.first.1 := by rw [x.scratch];exact bne_iff_ne.mpr a
  have d : x.stop=x.r.n := beq_iff_eq.mp ((x.conflict a).trans (bne_iff_ne.mpr b))
  have s : x.second.1 := by rw [x.tickets a b];exact bne_iff_ne.mpr c
  unfold outcome;rw [if_pos f,if_pos d,if_pos s]
  cases x.third.1 <;> rfl
theorem opened (ok : x.outcome=.accepted) : x.r.stop 0 x.r.n=x.r.n := by
  have h:=x.conflict (by rw [ok];decide)
  rw [ok] at h
  exact beq_iff_eq.mp h
end Request
end Vive.Core.Reference.Library.WordMap.Disjoint
