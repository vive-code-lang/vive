-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Progress.Network
import Vive.Analysis.Reachable.QueryProof

namespace Vive.Core.Effects.Progress
open Analysis.Reachable
open ControlFlow (ordered rank?)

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
  split at allowed <;> try contradiction
  rename_i enabled
  cases Except.ok.inj allowed
  exact ⟨taken,by simpa [List.isEmpty_iff] using enabled⟩

private theorem explored (admitted : certify code = .ok ()) :
    ∃ (worlds : List (World C)) (rows : List (Visit C)),
      reachableFromRoots [code.initial] (progressing code) = .ok worlds ∧
      (∀ w ∈ worlds, visits (w,progressing code w) ⊆ rows) ∧
      (∃ rank, ordered (lockEdges code rows) rank) ∧
      (∃ rank, ordered (rows.flatMap (Visit.waits code)) rank) := by
  obtain ⟨rows,ran,checked⟩ := Result.bind_ok admitted
  obtain ⟨worlds,found,entries⟩ := collectFromRoots_ok.mp ran
  refine ⟨worlds,rows,found,?_,?_⟩
  · intro w seen v present
    rw [entries]
    exact List.mem_flatMap.mpr ⟨w,seen,present⟩
  cases locks : rank? (lockEdges code rows) with
  | none => simp [checkOrders,locks] at checked
  | some l =>
    cases waits : rank? (rows.flatMap (Visit.waits code)) with
    | none => simp [checkOrders,locks,waits] at checked
    | some w => exact ⟨⟨l.val,l.property⟩,⟨w.val,w.property⟩⟩

private theorem transitions (found : reachableFromRoots [code.initial] (progressing code) = .ok worlds) :
    reachableFromRoots [code.initial] (successors code) = .ok worlds :=
  reachableFromRoots_transport found fun _ _ _ ok => (progressing_ok ok).1

private theorem visited (found : reachableFromRoots [code.initial] (progressing code) = .ok worlds)
    (history : Reach [code.initial] (successors code) w) : w ∈ worlds :=
  ((reachableFromRoots_exact (transitions found)).2.1 w).mpr history

/-- The compressed state space of a certified network can be enumerated
    from its successors, including cycles. -/
theorem certified_states (admitted : certify code = .ok ()) :
    ∃ worlds, reachableFromRoots [code.initial] (successors code) = .ok worlds := by
  obtain ⟨worlds,_,found,_⟩ := explored admitted
  exact ⟨worlds,transitions found⟩

/-- A finite history of enabled transitions in the projected resource
    machine ends either in completion or with a further enabled transition. -/
theorem progress (admitted : certify code = .ok ())
    (history : Reach [code.initial] (successors code) w) :
    ∃ xs, successors code w = .ok xs ∧ (complete w = true ∨ xs ≠ []) := by
  obtain ⟨worlds,_,found,_⟩ := explored admitted
  obtain ⟨xs,checked,_⟩ := (reachableFromRoots_exact found).2.2 w (visited found history)
  exact ⟨xs,progressing_ok checked⟩

/-- The same order covers all branches and all observed interleavings. -/
theorem lock_order (admitted : certify code = .ok ()) :
    ∃ rank : Identity → Nat, ∀ w,
      Reach [code.initial] (successors code) w →
      ∀ edge ∈ orderEdges code w, rank edge.1 < rank edge.2 := by
  obtain ⟨worlds,rows,found,included,⟨rank,all⟩,_⟩ := explored admitted
  refine ⟨rank,fun w history edge member => ?_⟩
  have held : w.resources.held.isEmpty = false := by
    cases empty : w.resources.held.isEmpty
    · rfl
    · simp [orderEdges,empty] at member
  have here := included w (visited found history)
  simp only [visits,held,Bool.false_and,Bool.false_eq_true,↓reduceIte] at here
  have present : edge ∈ rows.flatMap (fun v => orderEdges code v.world) :=
    List.mem_flatMap.mpr ⟨_,here List.mem_cons_self,member⟩
  have inSet : edge ∈ lockEdges code rows := by
    simpa [lockEdges,Std.HashSet.mem_iff_contains] using present
  simpa using List.all_eq_true.mp all edge inSet

omit [DecidableEq C] [Hashable C] in
theorem blocked_of_disabled (member : (who,Cursor.run pc) ∈ w.actors)
    (head : code.head pc = .act e y n) (request : e.wait = .send ∨ e.wait = .receive)
    (disabled : event w.resources who e = .ok []) : blockedChannel code w := by
  have opened : w.resources.channels.isEmpty = false := by
    cases channels : w.resources.channels with
    | nil => rcases request with h|h <;> simp [event,h,channels] at disabled
    | cons => rfl
  simp only [blockedChannel,opened,Bool.not_false,Bool.true_and,List.any_eq_true]
  refine ⟨_,member,?_⟩
  rcases request with h|h <;> simp [Network.event?,head,disabled,h,Except.toOption]

/-- Every projected step during an uninterrupted channel wait decreases
    one natural number, independently of which worker was scheduled. -/
theorem channel_order (admitted : certify code = .ok ()) :
    ∃ rank : World C → Nat, ∀ w next v,
      Reach [code.initial] (successors code) w →
      successors code w = .ok next → v ∈ next →
      blockedChannel code w = true → blockedChannel code v = true → rank v < rank w := by
  obtain ⟨worlds,rows,found,included,_,rank,all⟩ := explored admitted
  refine ⟨rank,fun w next v history taken selected before after => ?_⟩
  have seen := visited found history
  obtain ⟨xs,checked,_⟩ := (reachableFromRoots_exact found).2.2 w seen
  have same := Except.ok.inj ((progressing_ok checked).1.symm.trans taken)
  subst xs
  have opened : w.resources.channels.isEmpty = false := by
    simp only [blockedChannel,Bool.and_eq_true,Bool.not_eq_true'] at before
    exact before.1
  have here : ⟨w,next⟩ ∈ rows := by
    apply included w seen
    simp [visits,opened,checked,Except.toOption]
  have present : (v,w) ∈ rows.flatMap (Visit.waits code) := by
    refine List.mem_flatMap.mpr ⟨_,here,?_⟩
    simp [Visit.waits,before,after,selected]
  simpa using List.all_eq_true.mp all (v,w) present

end Vive.Core.Effects.Progress
