-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Producer.Merge

namespace Vive.Compiler.Optimization.OwnerDefaults.Producer
open Core.Initialization

variable {o : Observed}

def WellFormed (o : Observed) (n : Nat) :=
  (∀ i ∈ o.reads, i < n) ∧ ∀ w, o.escapes = some w → Written.Normal w n

def Needed (o : Observed) (i : Nat) :=
  i ∈ o.reads ∨ ∃ w, o.escapes = some w ∧ ¬ w.contains i

theorem individual (o : Observed) (i : Nat) :
    i ∈ o.individual ↔ i ∈ o.reads ∧ o.escapes.all (·.contains i) := by
  simp [Observed.individual,Std.HashSet.mem_toList]

private theorem individual_bounds (h : WellFormed o n) :
    Bounded n (o.individual.map (fun i => (i,i+1))) := by
  intro _ mem
  obtain ⟨i,h',rfl⟩ := List.mem_map.mp mem
  exact ⟨Nat.lt_succ_self _,h.1 _ ((individual o i).mp h').1⟩

private theorem singletons {xs : List Nat} : Covered (xs.map fun j => (j,j+1)) i ↔ i ∈ xs := by
  constructor
  · rintro ⟨_,h,inc⟩
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp h
    have same : i = j := by unfold Includes at inc; omega
    rw [same]; exact m
  · intro m
    exact ⟨(i,i+1),List.mem_map.mpr ⟨i,m,rfl⟩,by simp [Includes]⟩

private theorem intervals_bounds (h : WellFormed o n) : Bounded n (o.intervals n o.individual) := by
  unfold Observed.intervals
  cases have_ : o.escapes
  · exact individual_bounds h
  · apply gaps_bounds (individual_bounds h)
    intro i member
    exact ((h.2 _ have_).2 i (Std.HashSet.mem_toList.mp (List.mem_mergeSort.mp member))).2

private theorem intervals_cells (h : WellFormed o n) (i : Nat) :
    Covered (o.intervals n o.individual) i ↔ i < n ∧ Needed o i := by
  have bound := h.1 i
  cases have_ : o.escapes with
  | none =>
    simp only [Observed.intervals,have_,singletons,individual,Needed]
    by_cases m : i ∈ o.reads <;> simp_all
  | some w =>
    simp only [Observed.intervals,have_,complement (h.2 _ have_),singletons,individual,Needed]
    by_cases inside : i < n <;> by_cases kept : w.contains i <;> by_cases seen : i ∈ o.reads <;> simp_all

def count (o : Observed) (n : Nat) := o.individual.length + o.escapes.elim 0 (fun w => n-w.size)

def demand (o : Observed) (n : Nat) :=
  o.individual ++ o.escapes.elim [] (fun w => (List.range n).filter (!w.contains ·))

theorem demanded (h : WellFormed o n) :
    (demand o n).Nodup ∧ (demand o n).length = count o n ∧
      ∀ i, i ∈ demand o n ↔ i < n ∧ Needed o i := by
  have distinct : o.reads.toList.Nodup := by
    simpa only [List.Nodup,beq_eq_false_iff_ne] using Std.HashSet.distinct_toList (m := o.reads)
  have small : o.individual.Nodup := distinct.filter _
  cases seen : o.escapes with
  | none =>
    simp only [demand,seen,Option.elim_none,List.append_nil,count,Nat.add_zero]
    refine ⟨small,True.intro,?_⟩
    intro i
    rw [←intervals_cells h i]
    simp only [Observed.intervals,seen,singletons]
  | some w =>
    have valid := h.2 w seen
    simp only [demand,seen,Option.elim_some,count,List.length_append,valid.unwritten]
    refine ⟨List.pairwise_append.mpr ⟨small,List.nodup_range.filter _,?_⟩,True.intro,?_⟩
    · intro x hx y hy eq
      have hit := (individual _ _).mp hx
      have skip := (List.mem_filter.mp hy).2
      subst y
      simp_all
    · intro i
      rw [←intervals_cells h i]
      simp only [Observed.intervals,seen,complement valid,singletons,List.mem_append,List.mem_filter,List.mem_range]
      simp [or_comm]

theorem affordable (o : Observed) (n : Nat) :
    (o.ranges n).isSome ↔ 2 * count o n ≤ n := by
  change (if count o n == 0 then some [] else if count o n > n-count o n then none else some _).isSome ↔ _
  split <;> rename_i zero
  · simp only [beq_iff_eq] at zero
    simp [zero]
  · split <;> simp <;> omega

/-- The intervals are disjoint, ordered, and contain exactly the
    distinct words demanded by the analysis. -/
theorem ranges_exact (good : WellFormed o n) (got : o.ranges n = some rs) :
    Bounded n rs ∧ Separated rs ∧ ∀ i, Covered rs i ↔ i < n ∧ Needed o i := by
  change (if count o n == 0 then some [] else if count o n > n-count o n then none else some _) = _ at got
  split at got
  · rename_i zero
    cases Option.some.inj got
    obtain ⟨_,eq,entries⟩ := demanded good
    have empty : demand o n = [] := List.length_eq_zero_iff.mp (eq.trans (beq_iff_eq.mp zero))
    exact ⟨by simp [Bounded],by simp [Separated],by intro i; rw [←entries,empty]; simp [Covered]⟩
  split at got <;> try contradiction
  cases Option.some.inj got
  obtain ⟨bounds,sep,cover⟩ := coalesced (intervals_bounds good)
  exact ⟨bounds,sep,fun i => (cover i).trans (intervals_cells good i)⟩

end Vive.Compiler.Optimization.OwnerDefaults.Producer
