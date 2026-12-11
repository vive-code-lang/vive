-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! A stable merge of queued inputs. Each occupied level holds a run
    built by merging two runs of the preceding level. Removing a head
    leaves the remaining entries at their level. -/
namespace Vive.Analysis.Worklist.Ordered

variable {α : Type} (rank : α → Nat)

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

/-- Each occupied level stores its leading item separately. A singleton
    queue needs no list cell, and popping never visits an empty run. -/
inductive Queue (α : Type) where
  | empty
  | run (level : Nat) (first : α) (tail : List α) (more : Queue α)

namespace Queue

def singleton (x : α) : Queue α := .run 0 x [] .empty

def view : Queue α → List α
  | .empty => []
  | .run _ x xs rest => (x::xs).merge (view rest) (before rank)

theorem view_singleton (x : α) : view rank (singleton x) = [x] := by
  simp [view,singleton]

@[specialize] private def push (size : Nat) (x : α) (xs : List α) : Queue α → Queue α
  | .empty => .run size x xs .empty
  | q@(.run n y ys rest) =>
    if size != n then .run size x xs q
    else if before rank x y then push (size+1) x (xs.merge (y::ys) (before rank)) rest
    else push (size+1) y ((x::xs).merge ys (before rank)) rest

private theorem view_push (size : Nat) (x : α) (xs : List α) (q : Queue α) :
    view rank (push rank size x xs q) = (x::xs).merge (view rank q) (before rank) := by
  induction q generalizing size x xs with
  | empty => rfl
  | run n y ys rest ih =>
    rw [push]
    split
    · rfl
    rw [view,←assoc,List.cons_merge_cons]
    split <;> rw [ih]

/-- A new item precedes queued items of the same rank. -/
@[specialize] def insert (x : α) (q : Queue α) := push rank 0 x [] q

theorem view_insert (x : α) (q : Queue α) :
    view rank (insert rank x q) = [x].merge (view rank q) (before rank) :=
  view_push rank 0 x [] q

@[inline] private def remaining (level : Nat) (xs : List α) (rest : Queue α) :=
  match xs with
  | [] => rest
  | y::ys => .run level y ys rest

@[inline] private def take (n : Nat) (x : α) (xs : List α) (rest : Queue α)
    (earlier : Option (α × Queue α)) : α × Queue α :=
  match earlier with
  | none => (x,remaining n xs rest)
  | some (y,tail) => (y,.run n x xs tail)

/-- Search later levels without rebuilding a run until it wins. -/
@[specialize] private def popEarlier (limit : α) : Queue α → Option (α × Queue α)
  | .empty => none
  | .run n x xs rest =>
    if before rank limit x then
      (popEarlier limit rest).map fun (y,tail) => (y,.run n x xs tail)
    else some (take n x xs rest (popEarlier x rest))

@[specialize] def pop : Queue α → Option (α × Queue α)
  | .empty => none
  | .run n x xs rest => some (take n x xs rest (popEarlier rank x rest))

private theorem earlier_eq (q : Queue α) (limit : α) :
    popEarlier rank limit q = (pop rank q).filter (fun (y,_) => !before rank limit y) := by
  induction q generalizing limit with
  | empty => rfl
  | run n x xs rest ih =>
    rw [popEarlier,pop,ih,ih]
    cases pop rank rest with
    | none => by_cases ok : before rank limit x <;> simp [Option.filter,ok,take]
    | some item =>
      obtain ⟨y,ys⟩ := item
      by_cases a : rank limit ≤ rank x <;> by_cases b : rank x ≤ rank y <;>
        by_cases c : rank limit ≤ rank y <;> try omega
      all_goals simp [Option.filter,before,a,b,c,take]

theorem view_pop (q : Queue α) :
    view rank q = (pop rank q).elim [] (fun (x,t) => x :: view rank t) := by
  induction q with
  | empty => rfl
  | run n x xs rest ih =>
    have remain : view rank (remaining n xs rest) =
        xs.merge (view rank rest) (before rank) := by cases xs <;> simp [remaining,view]
    rw [view,pop,earlier_eq,ih]
    cases h : pop rank rest with
    | none => simp [take,remain,ih,h]
    | some result =>
      obtain ⟨y,ys⟩ := result
      by_cases earlier : before rank x y <;> simp [earlier,Option.filter,take,remain,ih,h,view]

end Queue
end Vive.Analysis.Worklist.Ordered
