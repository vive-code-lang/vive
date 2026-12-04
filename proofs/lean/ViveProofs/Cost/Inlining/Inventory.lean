-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Frames

/-! A duplicate-free set of reached names fits the size of its unrolled call tree. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

private def Cover (g : Surface.CallPlan.Calls) (roots : List String) (k : Nat) :=
  ∃ xs : List String, xs.length = k ∧ roots ⊆ xs ∧ (∀ x ∈ xs, CallPlan.children g x ⊆ xs)

private theorem cover (tree : CallPlan.Expansion g n k) : Cover g [n] k := by
  induction tree using CallPlan.Expansion.rec (motive_2 := fun names k _=>Cover g names k)
  case body n _ _ ih =>
    obtain ⟨xs,len,inside,closed⟩ := ih
    refine ⟨n::xs,by simp [len],by simp,?_⟩
    intro x mem y child
    right
    rcases List.mem_cons.mp mem with rfl | below
    · exact inside child
    exact closed x below child
  case nil => exact ⟨[],rfl,by simp,by simp⟩
  case cons _ _ first rest =>
    obtain ⟨left,l,il,cl⟩ := first
    obtain ⟨right,r,ir,cr⟩ := rest
    refine ⟨left ++ right,by simp [l,r],?_,?_⟩
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | below
      · exact List.mem_append.mpr (.inl (il List.mem_cons_self))
      exact List.mem_append.mpr (.inr (ir below))
    intro x mem y child
    rcases List.mem_append.mp mem with h | h
    · exact List.mem_append.mpr (.inl (cl _ h child))
    exact List.mem_append.mpr (.inr (cr _ h child))

theorem inventory {names : List String} (tree : CallPlan.Expansion g n k) (once : names.Nodup)
    (has : ∀ x ∈ names, CallPlan.Reaches g n x) : names.length ≤ k := by
  obtain ⟨xs,len,member,closed⟩ := cover tree
  have sub {y} (path : CallPlan.Reaches g n y) : y ∈ xs := by
    induction path with
    | root => exact member List.mem_cons_self
    | next _ edge ih => exact closed _ ih edge
  simpa [len] using Worklist.within (f := fun _ : String=>1) (ys := xs) once (fun x hx _=>sub (has x hx))

theorem ordered (p : Export.Prepared i g) : (emissionOrder i g).Nodup := by
  have once : g.physical.order.toList.Nodup := by
    rw [p.physical]; exact (CallPlan.inventory ..).1.1
  unfold emissionOrder
  apply List.nodup_cons.mpr
  refine ⟨by simp,?_⟩
  exact (List.mergeSort_perm ..).nodup_iff.mpr (once.sublist List.filter_sublist)

theorem within_tree (p : Export.Prepared i g) (small : Export.Small (Export.physicalCalls i) i.entry) :
    (emissionOrder i g).length ≤ Surface.CallPlan.expansions := by
  obtain ⟨_,e,le_⟩ := small
  exact Nat.le_trans (inventory e (ordered p) (fun x h=>(Export.order p x).mp h)) le_

end ViveProofs.Cost.Inlining
