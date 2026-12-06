-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Worklist

/-! A stable merge of queued inputs. Each occupied level holds a run
    built by merging two runs of the preceding level. Removing a head
    leaves the remaining entries at their level. -/
namespace Vive.Analysis.Worklist.Ordered

variable {α σ : Type} (rank : α → Nat)

@[inline] def before (x y : α) := decide (rank x ≤ rank y)

private theorem assoc (xs ys zs : List α) :
    (xs.merge ys (before rank)).merge zs (before rank) =
      xs.merge (ys.merge zs (before rank)) (before rank) := by
  rcases xs with _|⟨x,xs⟩
  · simp
  rcases ys with _|⟨y,ys⟩
  · simp
  rcases zs with _|⟨z,zs⟩
  · simp
  have hx := assoc xs (y::ys) (z::zs)
  have hy := assoc (x::xs) ys (z::zs)
  have hz := assoc (x::xs) (y::ys) zs
  by_cases a : rank x ≤ rank y <;> by_cases b : rank y ≤ rank z <;> by_cases c : rank x ≤ rank z <;>
    try omega
  all_goals simp only [List.cons_merge_cons,before,decide_eq_true_eq,a,b,c,if_true,if_false] at *
  all_goals first | exact congrArg (x :: ·) hx | exact congrArg (y :: ·) hy | exact congrArg (z :: ·) hz
termination_by xs.length + ys.length + zs.length

def prepend (new rest : List α) :=
  new.foldr (fun x ys => [x].merge ys (before rank)) rest

theorem prepend_perm (xs ys : List α) : (prepend rank xs ys).Perm (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    refine (List.merge_perm_append _).trans ?_
    exact ih.cons x

private abbrev Runs (α : Type) := List (Nat × List α)

private def view : Runs α → List α
  | [] => []
  | (_,xs)::more => xs.merge (view more) (before rank)

private def push (size : Nat) (xs : List α) : Runs α → Runs α
  | [] => [(size,xs)]
  | (n,ys)::more =>
    if size == n then push (size+1) (xs.merge ys (before rank)) more
    else (size,xs)::(n,ys)::more

private theorem view_push (size : Nat) (xs : List α) (q : Runs α) :
    view rank (push rank size xs q) = xs.merge (view rank q) (before rank) := by
  induction q generalizing size xs with
  | nil => rfl
  | cons head more ih =>
    obtain ⟨n,ys⟩ := head
    simp only [push]; split
    · rw [ih,assoc]; rfl
    · rfl

private def pop : Runs α → Option (α × Runs α)
  | [] => none
  | (_,[])::more => pop more
  | (n,x::xs)::more =>
    let head := (x, if xs.isEmpty then more else (n,xs)::more)
    match pop more with
    | none => some head
    | some (y,ys) =>
      if before rank x y then some head
      else some (y,(n,x::xs)::ys)

private theorem view_pop (q : Runs α) :
    view rank q = (pop rank q).elim [] (fun (x,t) => x :: view rank t) := by
  induction q with
  | nil => rfl
  | cons head more ih =>
    obtain ⟨n,_|⟨x,xs⟩⟩ := head
    · simpa [pop,view] using ih
    have remain : view rank (if xs.isEmpty then more else (n,xs)::more) =
        xs.merge (view rank more) (before rank) := by cases xs <;> simp [view]
    rw [view,pop,ih]
    cases h : pop rank more with
    | none => simp [remain,ih,h]
    | some result =>
      obtain ⟨y,ys⟩ := result
      by_cases take : before rank x y <;> simp [take,remain,ih,h,view]

private def put (xs : List α) (todo : Runs α) :=
  xs.foldr (fun x qs => push rank 0 [x] qs) todo

private theorem view_put (xs : List α) (q : Runs α) :
    view rank (put rank xs q) = prepend rank xs (view rank q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change view rank (push rank 0 [x] (put rank xs q)) = [x].merge (prepend rank xs (view rank q)) (before rank)
    rw [view_push,ih]

abbrev Expand (α σ : Type) := α → σ → Except String (List α × σ)

def visit (step : Expand α σ) : Visitor α σ := fun x rest state => do
  let (more,next) ← step x state
  return (prepend rank more rest,next)

private abbrev Reply (claim : Except String σ → Prop) := {out : Except String σ // claim out}

/-- The expected result occurs only in proofs. The executable passes
    the current runs and scopes directly from one expansion to the next. -/
@[specialize] private def walk {claim : Except String σ → Prop} [Nonempty (Reply claim)]
    (step : Expand α σ) (q : Runs α) (state : σ)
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
  walk rank step [(0,[first])] state (by
    intro hist out ran
    simp only [view,List.merge_right] at ran
    exact ran.result)

def run (first : α) (state : σ) (step : Expand α σ) :=
  (checked rank first state step).val

theorem run_eq : run rank first state step = Worklist.run [first] state (visit rank step) :=
  (checked rank first state step).property.symm

end Vive.Analysis.Worklist.Ordered
