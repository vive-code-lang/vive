-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Source.Operands

/-! Recover the task plan computed from the author's lexical block.
    The foreground cut, worker order and partition are exact, and the
    remainder is the corresponding suffix of the same block. -/
namespace ViveProofs.Scheduling.Workers.Source
open Vive.Surface
open Vive.Surface.Concurrency (Worker partition?)
open ViveProofs.Surface.Rewrite
open ViveProofs.Scheduling.Scope

structure Plans (p : Policy) (raw checked : Concurrency.Scope) : Prop where
  children : Paired (Origin p) raw.children checked.children
  foreground : Optional (Origin p) raw.foreground checked.foreground
  tail : Block p raw.tail checked.tail

private theorem optional_array {r : α → β → Prop} (h : Optional r a b) : Paired r a.toArray b.toArray := by
  cases a <;> cases b <;> simp_all [Optional,Paired,Each,Option.toArray]

theorem Plans.workers (h : Plans p x y) : Paired (Origin p) x.workers y.workers :=
  h.children.append (optional_array h.foreground)

theorem Plans.partition (h : Plans p x y) : partition? x = partition? y := Source.partition h.workers

private theorem foreground_origin (parsed : Parsed g body plan) (pair : Optional (WorkerPair p) x plan.foreground) :
    Optional (Origin p) x plan.foreground := by
  cases eq : plan.foreground <;> cases x <;> simp_all only [Optional]
  exact pair.origin parsed (by simp [Concurrency.Scope.workers,eq,Option.toArray])

/-- Re-executing the scope reader on the original block recovers the
    same scheduling choices and the exact unqualified captures. -/
theorem authored_plan (rel : Block p xs ys) (parsed : Parsed g ys checked) :
    ∃ raw, Parsed g xs raw ∧ Plans p raw checked := by
  obtain ⟨kids,leading,pair⟩ := children rel parsed.launches
  obtain ⟨fg,following,opts⟩ := follows rel parsed.follows
  let plan : Concurrency.Scope := ⟨kids,fg,xs.extract checked.workers.size xs.size⟩
  have plans : Plans p plan checked := by
    refine ⟨pair.adapt (fun _ _ mem h => h.origin parsed ?_),foreground_origin parsed opts,?_⟩
    · simp [Concurrency.Scope.workers,mem]
    · rw [parsed.tail]
      change Block p (xs.extract checked.workers.size xs.size) _
      rw [rel.1]
      exact rel.extract _ _
  refine ⟨plan,⟨leading,?_,?_,?_,?_⟩,plans⟩
  · intro h
    have zero : checked.children.size = 0 := by rw [←plans.children.1,h]; rfl
    exact parsed.nonempty (Array.size_eq_zero_iff.mp zero)
  · rw [plans.children.1]
    exact following
  · rw [plans.workers.1]
  · intro w member
    obtain ⟨u,hit,same⟩ := plans.workers.mem_left member
    rw [plans.partition,same.direct]
    exact parsed.operands u hit

end ViveProofs.Scheduling.Workers.Source
