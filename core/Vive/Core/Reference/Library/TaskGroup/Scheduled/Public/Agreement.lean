-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Callbacks

/-! A public group's final cancellation status is determined
    by the initial flag and the possible isolated callback
    failures on its original jobs. With no failure its
    complete result agrees under every schedule. -/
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

def Failing (f : Method p dst) (x : Input) :=
  ∃ (i : Nat) (job : Value) (m : Memory) (v : Value) (n : Memory), x.jobs[i]? = some job ∧ Lane.computes f x.policy job m false v n

theorem Partition.cancelled (h : Partition f x flag xs final_) : final_ = true ↔ flag = true ∨ Failing f x := by
  constructor
  · intro yes
    rcases h.status.mp yes with set_|⟨e,member,error⟩
    · exact .inl set_
    · obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨_,input,work⟩ := h.each k e at_
      exact .inr ⟨e.index,e.job,{},e.result,{},input,error ▸ work {}⟩
  · rintro (initial|⟨i,job,m,v,n,item,run⟩)
    · exact h.status.mpr (.inl initial)
    cases eq : final_
    · have all_ := h.all eq
      have valid := (Array.getElem?_eq_some_iff.mp item).1
      let k := x.jobs.size-1-i
      have fit : k < xs.length := by omega
      obtain ⟨where_,found,work⟩ := h.each k xs[k] (getElem?_pos xs k fit)
      have idx : xs[k].index = i := by omega
      rw [idx,item] at found
      rw [Option.some.inj found] at run
      have fail := (Workers.computed (work m) run).1
      exact eq.symm.trans (h.status.mpr (.inr ⟨xs[k],List.getElem_mem fit,fail⟩))
    · rfl

theorem Partition.final_eq (h : Partition f x flag xs last) (h' : Partition f x flag ys other) : last = other :=
  Bool.eq_iff_iff.mpr (h.cancelled.trans h'.cancelled.symm)

theorem Partition.agree (h : Partition f x flag xs last) (h' : Partition f x flag ys other)
    (complete : flag = true ∨ ¬Failing f x) : xs = ys := by
  by_cases req : flag = true
  · rw [h.idle req,h'.idle req]
  have no : last = false := Bool.eq_false_iff.mpr (mt h.cancelled.mp (not_or.mpr ⟨req,complete.resolve_left req⟩))
  have sizes : xs.length = ys.length := (h.all no).trans (h'.all ((h.final_eq h').symm.trans no)).symm
  obtain eq|eq := h.compare h'
  · exact eq.eq_of_length sizes
  · exact (eq.eq_of_length sizes.symm).symm

theorem Complete.store (a : Complete f x base n flag r₁ after) (b : Complete f x base n flag r₂ other) : after = other := by
  obtain ⟨_,_,xs,_,rfl⟩ := a
  obtain ⟨_,_,ys,_,rfl⟩ := b
  rw [xs.final_eq ys]

theorem Complete.value (a : Complete f x base n flag r₁ s) (b : Complete f x base n flag r₂ t_)
    (yes : flag = true ∨ ¬Failing f x) : r₁ = r₂ := by
  obtain ⟨_,_,xs,rfl,_⟩ := a
  obtain ⟨_,_,ys,rfl,_⟩ := b
  rw [xs.agree ys yes]

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
