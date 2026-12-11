-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Progress.Network
import Vive.Analysis.Reachable.QueryProof

namespace Vive.Core.Effects.Progress
open Analysis.Reachable

variable {C : Type} [DecidableEq C] [Hashable C]

theorem frontier_order {m : Network C} (success : frontier m at_ = .ok xs) :
    ∃ bs, reachableFromRoots [at_] (quiet m) = .ok bs ∧
      xs = bs.flatMap fun b => (boundary m b).toList :=
  collectFromRoots_ok.mp success

theorem frontier_exact (m : Network C) (success : frontier m at_ = .ok xs) :
    c ∈ xs ↔ ∃ b, Reach [at_] (quiet m) b ∧ boundary m b = some c := by
  obtain ⟨reached,ran,rfl⟩ := frontier_order success
  have exact_ := (reachableFromRoots_exact ran).2.1
  simp only [List.mem_flatMap,Option.mem_toList,Option.mem_def,exact_]

variable {code : Network C}

private theorem progressing_ok (ok : progressing code w = .ok xs) :
    successors code w = .ok xs ∧ (complete w = true ∨ xs ≠ []) := by
  unfold progressing at ok
  obtain ⟨next,taken,allowed⟩ := Result.bind_ok ok
  by_cases done : complete w = true
  · simp [done] at allowed
    subst xs
    exact ⟨taken,.inl done⟩
  · cases next with
    | nil => simp [done] at allowed
    | cons a b =>
      simp at allowed
      subst xs
      exact ⟨taken,.inr (by simp)⟩

private theorem visited (found : reachableFromRoots [code.initial] (progressing code) = .ok worlds)
    (history : Reach [code.initial] (successors code) w) :
    w ∈ worlds := by
  obtain ⟨_,exactly,closed⟩ := reachableFromRoots_exact found
  induction history with
  | root entry => exact (exactly _).2 (.root entry)
  | step _ taken selected prior =>
    obtain ⟨next,checked,included⟩ := closed _ prior
    have same := Except.ok.inj ((progressing_ok checked).1.symm.trans taken)
    subst next
    exact included _ selected

/-- The compressed state space of a certified network can be enumerated
    from its successors, including cycles. -/
theorem certified_states (admitted : certify code = .ok ()) :
    ∃ worlds, reachableFromRoots [code.initial] (successors code) = .ok worlds := by
  obtain ⟨_,found,_⟩ := Result.bind_ok admitted
  obtain ⟨states,roots,closed⟩ := admits_iff_finite_solution.mp ⟨_,found⟩
  apply admits_iff_finite_solution.mpr
  refine ⟨states,roots,fun w member => ?_⟩
  obtain ⟨xs,ok,next⟩ := closed w member
  exact ⟨xs,(progressing_ok ok).1,next⟩

/-- A finite history of enabled transitions in the projected resource
    machine ends either in completion or with a further enabled transition. -/
theorem progress (admitted : certify code = .ok ())
    (history : Reach [code.initial] (successors code) w) :
    ∃ xs, successors code w = .ok xs ∧ (complete w = true ∨ xs ≠ []) := by
  obtain ⟨worlds,found,_⟩ := Result.bind_ok admitted
  obtain ⟨xs,checked,_⟩ := (reachableFromRoots_exact found).2.2 w (visited found history)
  exact ⟨xs,progressing_ok checked⟩

/-- The same order covers all branches and all observed interleavings. -/
theorem lock_order (admitted : certify code = .ok ()) :
    ∃ rank : Identity → Nat, ∀ w,
      Reach [code.initial] (successors code) w →
      ∀ edge ∈ orderEdges code w, rank edge.1 < rank edge.2 := by
  obtain ⟨worlds,found,checked⟩ := Result.bind_ok admitted
  unfold checkOrders at checked
  let edges := (Std.HashSet.ofList (worlds.flatMap (orderEdges code))).toList
  cases solved : rank? edges with
  | none => simp [edges] at solved; simp [solved,bind,Except.bind] at checked
  | some proof =>
    refine ⟨proof.val,fun w history edge member => ?_⟩
    have path := List.mem_flatMap.mpr ⟨w,visited found history,member⟩
    have present : edge ∈ edges := by simpa only [edges, Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains, Std.HashSet.contains_ofList, List.contains_iff_mem] using path
    simpa [ordered] using List.all_eq_true.mp proof.property edge present

/-- Every projected step during an uninterrupted channel wait decreases
    one natural number, independently of which worker was scheduled. -/
theorem channel_order (admitted : certify code = .ok ()) :
    ∃ rank : World C → Nat, ∀ w next v,
      Reach [code.initial] (successors code) w →
      successors code w = .ok next → v ∈ next →
      blockedChannel code w = true → blockedChannel code v = true → rank v < rank w := by
  obtain ⟨worlds,found,checked⟩ := Result.bind_ok admitted
  unfold checkOrders at checked
  cases solved : rank? (waitingEdges code worlds) with
  | none =>
    cases locks : rank? (Std.HashSet.ofList (worlds.flatMap (orderEdges code))).toList <;>
      simp [locks,solved,bind,Except.bind] at checked
  | some proof =>
    refine ⟨proof.val,fun w next v history taken selected before after => ?_⟩
    have present : (v,w) ∈ waitingEdges code worlds := by
      unfold waitingEdges
      refine List.mem_flatMap.mpr ⟨w,List.mem_filter.mpr ⟨visited found history,before⟩,?_⟩
      simp only [taken, Except.toOption, Option.getD_some]
      exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨selected,after⟩,rfl⟩
    simpa [ordered] using List.all_eq_true.mp proof.property (v,w) present

end Vive.Core.Effects.Progress
