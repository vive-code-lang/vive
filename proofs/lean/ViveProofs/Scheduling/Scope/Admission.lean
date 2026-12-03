-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Launch
import ViveProofs.Scheduling.Scope.Foreground
import ViveProofs.Scheduling.Scope.Captures

namespace ViveProofs.Scheduling.Scope
open Vive.Surface Vive.Surface.Concurrency

/-- S-TASK-001. A scope begins with all of its launch bindings in
    lexical order. The next statement supplies a foreground worker
    exactly when it is an independent direct call. The rest of the
    source block is the continuation. -/
structure Parsed (group : Token) (body : Array Stmt) (plan : Concurrency.Scope) : Prop where
  launches : Leading group body.toList plan.children.toList
  nonempty : plan.children ≠ #[]
  follows : Follows body[plan.children.size]? plan.foreground
  tail : plan.tail = body.extract plan.workers.size body.size
  operands : ∀ w ∈ plan.workers, Direct (partition? plan).isSome w.call

private theorem distance (xs : Array Worker) (front : Option Worker) :
    (if front.isSome then xs.size+1 else xs.size) = (xs ++ front.toArray).size := by
  cases front <;> simp [Option.toArray]

private theorem checked {spec : Concurrency.Scope} :
    each spec.workers (fun w => checkCall path w.call (partition? spec).isSome) = .ok () ↔
    ∀ w ∈ spec.workers, Direct (partition? spec).isSome w.call := by
  rw [each_iff]
  simp only [direct_iff]

/-- Characterize the actual parser called by elaboration, admission
    and lowering. Any successful parse satisfies all five clauses,
    and any plan with those clauses is the parser's exact result. -/
theorem scope_iff : scope path group body = .ok spec ↔ Parsed group body spec := by
  constructor
  · intro ok
    unfold scope at ok
    obtain ⟨children,read,ok⟩ := Vive.Core.Result.bind_ok ok
    dsimp only at ok
    split at ok
    · cases ok
    · rename_i notEmpty
      simp only [pure_bind] at ok
      obtain ⟨_,args,ok⟩ := Vive.Core.Result.bind_ok ok
      cases ok
      exact ⟨launches_iff.mp read,by simpa using notEmpty,follows_iff.mpr rfl,
        by simp only [distance,Concurrency.Scope.workers],checked.mp args⟩
  · obtain ⟨children,front,tail⟩ := spec
    rintro ⟨starts,nonempty,foreground,rest,operands⟩
    change children ≠ #[] at nonempty
    have begin := (launches_iff (path := path)).mpr starts
    have pick := follows_iff.mp foreground
    dsimp only at begin pick
    have inputs := (checked (path := path)).mpr operands
    change tail = body.extract (children ++ front.toArray).size body.size at rest
    unfold scope
    change launches path group body = pure children at begin
    rw [begin,pure_bind]
    simp only [Array.isEmpty_iff,nonempty,↓reduceIte,pure_bind,pick,distance,←rest]
    change (each _ _ >>= _) = _
    rw [inputs]
    rfl

theorem Parsed.origin {i : Nat} (plan : Parsed group body spec) (at_ : spec.children[i]? = some child) :
    ∃ st, body[i]? = some st ∧ Launch group st child := by
  simpa using plan.launches.origin (i := i) (by simpa using at_)

/-- The optional foreground immediately follows the last spawned
    child. Its own arguments are independent of the join. -/
theorem Parsed.foreground (h : Parsed group body spec) (has : spec.foreground = some front) :
    ∃ st, body[spec.children.size]? = some st ∧ Foreground st front := (h.follows front).mp has

theorem Parsed.size (h : Parsed group body spec) : 0 < spec.children.size ∧ spec.workers.size ≤ body.size := by
  have len := h.launches.maximal.1
  simp only [Array.length_toList] at len
  refine ⟨?_,?_⟩
  · apply Nat.pos_of_ne_zero
    simpa using h.nonempty
  · unfold Concurrency.Scope.workers
    cases eq : spec.foreground with
    | none => simpa using len
    | some front =>
      obtain ⟨s,hit,_⟩ := h.foreground eq
      simpa using (Array.getElem?_eq_some_iff.mp hit).1

/-- Recursive callers retain the parser's plan together with the
    size of its continuation. -/
theorem read_iff : readScope path group body = .ok plan ↔ Parsed group body plan.val := by
  rw [← scope_iff (path := path)]
  unfold readScope
  split <;> cases plan <;> simp_all

end ViveProofs.Scheduling.Scope
