-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.Accounting

/-! Every journal position has a unique original job and an actual
    published result at that index. A failing callback cancels
    all later claims in the serial execution. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open Claim (Request)
variable {r t : Request} {e : Event}

structure Placed (r t : Request) (k : Nat) (e : Event) : Prop where
  index : e.index + k + 1 = r.jobs.size
  input : r.jobs[e.index]? = some e.job
  vacant : r.arena[e.index]? = some .vacant
  output : t.arena[e.index]? = some (.filled (outcome e.ok e.result))

theorem History.position (h : History act r c xs t d) (at_ : xs[k]? = some e) : Placed r t k e := by
  induction h generalizing k with
  | nil => simp at at_
  | @next r ok v m xs t d job tail ih =>
    obtain ⟨count,input,_,vacant,_⟩ := Request.account job.claimed
    cases k with
    | zero =>
      have eq := Option.some.inj at_
      subst e
      refine ⟨count.symm,input,vacant,?_⟩
      have away : Outside (advance r ok v m) t r.index.toNat := .inr (by rw [advance_size]; omega)
      exact (tail.untouched away).trans job.filled
    | succ k =>
      obtain ⟨index,left,old,right⟩ := ih (k := k) at_
      simp only [advance_size] at index
      have lt : e.index < r.jobs.size - 1 := by omega
      have ne : r.index.toNat ≠ e.index := by omega
      simp only [advance,Array.getElem?_pop,if_pos lt] at left
      rw [job.published,Array.getElem?_setIfInBounds_ne ne] at old
      exact ⟨by omega,left,old,right⟩

theorem History.locate (h : History act r c xs t d) (done_ : t.jobs.size ≤ i) (bound : i < r.jobs.size) :
    ∃ e, xs[r.jobs.size-1-i]? = some e ∧ e.index = i ∧ r.jobs[i]? = some e.job ∧
      t.arena[i]? = some (.filled (outcome e.ok e.result)) := by
  have count := h.count
  have k : r.jobs.size-1-i < xs.length := by omega
  have here := List.getElem?_eq_getElem k
  obtain ⟨pos,left,_,right⟩ := h.position here
  have eq : (xs[r.jobs.size-1-i]).index = i := by omega
  rw [eq] at left right
  exact ⟨_,here,eq,left,right⟩

theorem History.cancelled (h : History act r true xs t d) : xs = [] ∧ t = r ∧ d = true := by
  cases h; exact ⟨rfl,rfl,rfl⟩

theorem History.error (h : History act r c xs t d) (at_ : xs[k]? = some e) (fail : e.ok = false) :
    k+1 = xs.length ∧ d = true := by
  induction h generalizing k with
  | nil => simp at at_
  | @next r ok v m ys t d job tail ih =>
    cases k with
    | zero =>
      have eq := Option.some.inj at_
      subst e
      change ok = false at fail
      subst ok
      obtain ⟨rfl,_,last⟩ := tail.cancelled
      exact ⟨rfl,last⟩
    | succ k =>
      obtain ⟨bound,last⟩ := ih (k := k) at_
      exact ⟨congrArg Nat.succ bound,last⟩

theorem History.flag (h : History act r c xs t d) : d = (c || xs.any (fun e => !e.ok)) := by
  induction h with
  | nil => simp
  | next _ _ ih => simpa [event] using ih

def Space (r : Request) := ∀ i, i < r.jobs.size → r.arena[i]? = some .vacant

theorem History.space (h : History act r c xs t d) (initial_ : Space r) : Space t := by
  intro i hi
  have count := h.count
  rw [h.untouched (.inl hi),initial_ i (by omega)]

theorem History.complete (h : History act r c xs t d) (initial_ : Space r) (done_ : ended t d) :
    d = true ∨ t.jobs = #[] := by
  rcases done_ with set|refused
  · exact .inl set
  right
  apply Array.size_eq_zero_iff.mp
  by_cases left : t.jobs.size = 0
  · exact left
  have pos : 0 < t.jobs.size := by omega
  have vacant := h.space initial_ (t.jobs.size-1) (by omega)
  have accepts := Request.precondition.mpr ⟨show t.more from decide_eq_true pos,vacant⟩
  rw [refused] at accepts
  cases accepts

end Vive.Core.Reference.Library.TaskGroup.Lane
