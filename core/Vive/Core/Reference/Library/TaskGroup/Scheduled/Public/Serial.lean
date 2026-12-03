-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Agreement
import Vive.Core.Reference.Library.TaskGroup.Group.Outcome

/-! Compare the successful public result with a serial
    invocation on the same jobs. The hosted schedule
    consumes every serially claimed job with the same
    callback result and may extend that suffix on failure. -/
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

variable (h : Partition f x flag xs final_)
  (s : Lane.History (Lane.computes f) x.prepared flag ys t d_)

include h s in
theorem Partition.serial : ys.IsPrefix xs := by
  have common := h.common (serialWitness s)
  by_cases le : ys.length ≤ xs.length
  · exact common.symm.prefix_ le
  have up : final_ = true := by
    cases eq : final_
    · have full := h.all eq
      have count : t.jobs.size + ys.length = x.jobs.size := s.count
      omega
    · rfl
  rcases h.status.mp up with initial|⟨e,mem,fail⟩
  · subst flag
    rw [s.cancelled.1]
    exact List.nil_prefix
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
  have bound := (List.getElem?_eq_some_iff.mp at_).1
  have fit : i < ys.length := by omega
  have known := getElem?_pos ys i fit
  rw [←common _ _ _ at_ known] at known
  have last := (s.error known fail).1
  omega

include h s in
theorem Partition.final_serial (end_ : Lane.ended t d_) : d_ = final_ := by
  have same := h.serial s
  have eq : d_ = true ↔ flag = true ∨ ∃ e ∈ ys, e.ok = false := by
    rw [s.flag]
    simp
  cases assigned : d_
  · have full : ys.length = x.jobs.size := by
      have count : t.jobs.size + ys.length = x.jobs.size := s.count
      have empty := (s.complete x.space end_).resolve_left (by simp [assigned])
      simpa [empty] using count
    have exact_ : ys = xs := same.eq_of_length (by have := same.length_le; have := h.size; omega)
    rw [exact_,←h.status] at eq
    exact assigned.symm.trans (Bool.eq_iff_iff.mpr eq)
  · apply Eq.symm
    apply h.status.mpr
    rcases eq.mp assigned with prior|⟨e,mem,bad⟩
    · exact .inl prior
    · exact .inr ⟨e,same.subset mem,bad⟩

def Extends (x : Input) (serial concurrent : Slots) :=
  ∃ xs more, serial = Group.returned x xs ∧ concurrent = Group.returned x (xs ++ more) ∧
    (more ≠ [] → ∃ e, xs.getLast? = some e ∧ e.ok = false)

theorem Complete.refines {serial : Slots} (public_ : Complete f x base n flag out after)
    (ordinary : Group.Complete (Lane.computes f) x base n flag serial host) : Extends x serial out ∧ host = after := by
  obtain ⟨xs,final_,h,rfl,rfl⟩ := public_
  obtain ⟨ys,t,d_,s,end_,rfl,rfl⟩ := ordinary
  have tagged := h.final_serial s end_
  refine ⟨?_,by rw [tagged]⟩
  obtain ⟨more,rfl⟩ := h.serial s
  refine ⟨ys,more,rfl,rfl,fun extra => ?_⟩
  have raised_ : d_ = true := by
    rcases s.complete x.space end_ with yes|none
    · exact yes
    have size : t.jobs.size + ys.length = x.jobs.size := s.count
    have cap := h.size
    rw [List.length_append] at cap
    rw [none,Array.size_empty] at size
    have also : more.length ≠ 0 := mt List.eq_nil_of_length_eq_zero extra
    omega
  have mark := s.flag
  rw [raised_] at mark
  have clear : flag ≠ true := by
    intro up; have emp := h.idle up
    exact extra (List.append_eq_nil_iff.mp emp).2
  obtain ⟨e,member,failed⟩ : ∃ e ∈ ys, e.ok = false := by simpa [clear] using mark.symm
  obtain ⟨j,where_⟩ := List.mem_iff_getElem?.mp member
  have index_ := (s.error where_ failed).1
  exact ⟨e,by simpa [List.getLast?_eq_getElem?,←index_] using where_,failed⟩

theorem Report.refines {serial : Slots} (init : Group.live x base n flag)
    (public_ : Report l x base n flag (.returned true out) m after)
    (ordinary : Group.Outcome l.act x base n flag (.returned true serial) mem host) :
    Extends x serial out ∧ host = after :=
  (Report.success init public_).refines (Group.Outcome.success init ordinary)

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
