-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.OrderedQueue
import Vive.Analysis.Worklist

namespace Vive.Analysis.Worklist.Ordered
open Queue (view pop view_pop)

variable {α σ : Type} (rank : α → Nat)

def prepend (new rest : List α) :=
  new.foldr (fun x ys => [x].merge ys (before rank)) rest

theorem prepend_perm (xs ys : List α) : (prepend rank xs ys).Perm (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    refine (List.merge_perm_append _).trans ?_
    exact ih.cons x

private def put (xs : List α) (todo : Queue α) :=
  xs.foldr (Queue.insert rank) todo

private theorem view_put (xs : List α) (q : Queue α) :
    view rank (put rank xs q) = prepend rank xs (view rank q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change view rank (Queue.insert rank x (put rank xs q)) = [x].merge (prepend rank xs (view rank q)) (before rank)
    rw [Queue.view_insert,ih]

abbrev Expand (α σ : Type) := α → σ → Except String (List α × σ)

def visit (step : Expand α σ) : Visitor α σ := fun x rest state => do
  let (more,next) ← step x state
  return (prepend rank more rest,next)

private abbrev Reply (claim : Except String σ → Prop) := {out : Except String σ // claim out}

/-- The expected result occurs only in proofs. The executable passes
    the current runs and scopes directly from one expansion to the next. -/
@[specialize] private def walk {claim : Except String σ → Prop} [Nonempty (Reply claim)]
    (step : Expand α σ) (q : Queue α) (state : σ)
    (keep : ∀ history out, Run (visit rank step) (view rank q) state history out → claim out) : Reply claim :=
  match popped : pop rank q with
  | none => ⟨.ok state, by
      have empty : view rank q = [] := by rw [view_pop,popped]; rfl
      rw [empty] at keep
      exact keep _ _ .empty⟩
  | some (x,tail) =>
    have head : view rank q = x :: view rank tail := by rw [view_pop,popped]; rfl
    match did : step x state with
    | .error why => ⟨.error why, by
        rw [head] at keep
        exact keep _ _ (.failed (by simp only [visit,did]; rfl))⟩
    | .ok (more,next) => walk step (put rank more tail) next (by
        intro history out ran
        rw [head] at keep
        rw [view_put] at ran
        exact keep _ _ (.step (by simp only [visit,did]; rfl) ran))
partial_fixpoint

private def checked (first : α) (state : σ) (step : Expand α σ) :
    Reply (Worklist.run [first] state (visit rank step) = ·) :=
  haveI : Nonempty (Reply (Worklist.run [first] state (visit rank step) = ·)) := ⟨⟨_,rfl⟩⟩
  walk rank step (Queue.singleton first) state (by
    intro hist out ran
    rw [Queue.view_singleton] at ran
    exact ran.result)

def run (first : α) (state : σ) (step : Expand α σ) :=
  (checked rank first state step).val

theorem run_eq : run rank first state step = Worklist.run [first] state (visit rank step) :=
  (checked rank first state step).property.symm

end Vive.Analysis.Worklist.Ordered
