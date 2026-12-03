-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Registration

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration (Problem)
open Vive.Surface.Concurrency (Worker)

private theorem worker_children {s : Concurrency.Scope} (h : w ∈ s.children.toList) : w ∈ s.workers := by
  simp [Concurrency.Scope.workers,Array.mem_toList_iff.mp h]

private theorem worker_front {s : Concurrency.Scope} (h : s.foreground = some w) : w ∈ s.workers := by
  simp [Concurrency.Scope.workers,h,Option.toArray]

/-- Registration creates one obligation per child at the current
    loop depth. Neither worker snapshots nor the foreground call
    consume those obligations. -/
theorem launched (p : Parsed group raw spec) (start : s.pending.isEmpty)
    (children : Acquired spec.children.toList (enter s) a) (fore : Prepared spec.foreground a b) :
    depth b = (s.inside,s.inside) ∧ ∀ name, owed b name = (labels spec.children.toList).count name := by
  have zero : owed (enter s) = empty := owed_empty start
  have known : Registered (enter s) := fun _ h => (h (by rw [zero])).elim
  obtain ⟨d,_,added⟩ := acquire children (Nat.le_refl _) known (fun _ h => worker_idle p (worker_children h))
  have next := foreground fore (fun _ h => worker_idle p (worker_front h))
  have placed : entered a := by unfold entered; rw [←d]; exact Nat.le_refl _
  refine ⟨(d.trans next.frame.depth).symm,fun x => ?_⟩
  rw [←next.retains placed,added,zero,Nat.zero_add]

private theorem nodup {xs : List String} (bound : ∀ x, xs.count x ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have once := bound x
    rw [List.count_cons_self] at once
    refine List.nodup_cons.mpr ⟨List.count_eq_zero.mp (by omega),ih ?_⟩
    intro y
    have hy := bound y
    rw [List.count_cons] at hy
    omega

/-- Every finite lexical path through the continuation consumes
    a permutation of precisely the distinct launch names. -/
structure ExactlyOnce (spec : Concurrency.Scope) : Prop where
  distinct : (labels spec.children.toList).Nodup
  uses : ofBlock spec.tail names exit_ → names.Perm (labels spec.children.toList)

private theorem counts {spec : Concurrency.Scope} (init : depth s = (i,i))
    (start : ∀ name, owed s name = (labels spec.children.toList).count name)
    (end_ : t.pending.isEmpty) (flow : Follows false (ofBlock spec.tail) s t) : ExactlyOnce spec := by
  have at_ : accessible s := by unfold accessible; rw [init]
  have inside : entered s := Nat.le_of_eq at_.symm
  refine ⟨nodup (fun x => ?_),fun path => List.perm_iff_count.mpr (fun x => ?_)⟩
  · rw [←start]; unfold owed; split <;> omega
  · have eq := (flow.history inside).counts path (.inl at_) x
    simpa [start,owed_empty end_] using eq.symm

theorem closed (h : Closed group raw visit s flag t)
    (tail : ∀ plan, Parsed group raw plan → Controls (ofBlock plan.tail) (visit plan.tail)) :
    ∃ plan, Parsed group raw plan ∧ ExactlyOnce plan ∧ Flow s t (enclosed (ofBlock plan.tail)) flag := by
  obtain ⟨spec,_,_,_,parsed,child,fore,ran,settled,rfl⟩ := h.inferred
  obtain ⟨init,positions⟩ := launched parsed h.before child fore
  obtain ⟨flow,transfers⟩ := tail _ parsed _ _ _ ran
  refine ⟨spec,parsed,counts init positions settled flow,⟨⟨?_,by simp⟩,fun _ => ?_⟩,?_⟩
  · have d := congrArg Prod.fst (flow.frame.depth.symm.trans init)
    exact Prod.ext d.symm rfl
  · rw [owed_empty h.before,owed_empty h.restored.1]
    exact .enclosed
  · rintro ⟨_,_,bad | ⟨ns,ok⟩⟩
    · cases bad
    · exact transfers ⟨ns,ok⟩

end ViveProofs.Scheduling.Scope.Usage
