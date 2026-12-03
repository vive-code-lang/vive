-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Result

/-! Positions claimed by two schedules have the same job
    and callback result. The comparison includes serial
    replays whose callback starts on its actual memory. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Public

open Interleaving.CallTree (Chain Selection serial select? projectedOracle)
open Interleaving.Hosted (Driver)
open Dialogue (Method)
open Inventory (Scene)
variable {d : Driver σ} {load : σ → Store} {l : Group.Linked source p q}
  {f : Method p dst} {r t : Claim.Request}

open Lane (Event)
open Group (Input)
variable {x : Input} {xs ys : List Event}

def Witnessed (f : Method p dst) (r : Claim.Request) (xs : List Event) :=
  ∀ (k : Nat) e, xs[k]? = some e → e.index + k + 1 = r.jobs.size ∧ r.jobs[e.index]? = some e.job ∧
    ∃ m n, Lane.computes f r.policy e.job m e.ok e.result n

theorem Partition.witnessed (h : Partition f x flag xs d_) : Witnessed f x.prepared xs := by
  intro i e at_
  obtain ⟨index_,job,task⟩ := h.each i e at_
  exact ⟨index_,job,{},{},task {}⟩

private theorem callback {e : Event} {i : Nat} (h : Lane.History (Lane.computes f) r c xs t b) (at_ : xs[i]? = some e) :
    ∃ m n, Lane.computes f r.policy e.job m e.ok e.result n := by
  induction h generalizing i with
  | nil => simp at at_
  | next done_ _ ih =>
    cases i with
    | zero => cases at_; exact ⟨_,_,done_.work⟩
    | succ i => exact ih (i := i) at_

theorem serialWitness (h : Lane.History (Lane.computes f) r c xs t d_) : Witnessed f r xs := by
  intro k e at_
  have claimed := h.position at_
  exact ⟨claimed.index,claimed.input,callback h at_⟩

def Common (xs ys : List Event) := ∀ (i : Nat) a b, xs[i]? = some a → ys[i]? = some b → a = b

theorem Common.symm (h : Common xs ys) : Common ys xs := fun i a b ha hb => (h i b a hb ha).symm

theorem Common.prefix_ (same : Common xs ys) (le : xs.length ≤ ys.length) : xs.IsPrefix ys := by
  apply List.prefix_iff_eq_take.mpr
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  by_cases hi : i < xs.length
  · have hj := Nat.lt_of_lt_of_le hi le
    rw [if_pos hi,getElem?_pos xs i hi,getElem?_pos ys i hj]
    exact congrArg some (same _ _ _ (getElem?_pos xs i hi) (getElem?_pos ys i hj))
  · rw [if_neg hi,List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem Partition.common (s : Partition f x flag xs d_) (w : Witnessed f x.prepared ys) : Common xs ys := by
  intro i a b first second
  obtain ⟨idx,job,act⟩ := s.each i a first
  obtain ⟨id_,task,m,n,run⟩ := w i b second
  change b.index + i + 1 = x.jobs.size at id_
  have eq : b.index = a.index := by omega
  change x.jobs[b.index]? = some b.job at task
  rw [eq,job] at task
  have value := Option.some.inj task
  rw [←value] at run
  obtain ⟨status,res,_⟩ := Workers.computed (act m) run
  cases a; cases b; simp_all

theorem Partition.compare (s : Partition f x flag xs d_) (other : Partition f x flag ys c) :
    xs.IsPrefix ys ∨ ys.IsPrefix xs := by
  have common := s.common other.witnessed
  rcases Nat.le_total xs.length ys.length with le|ge
  · exact .inl (common.prefix_ le)
  · exact .inr (common.symm.prefix_ ge)

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
