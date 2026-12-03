-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pass
import Vive.Core.Result

/-! VC-018, VC-019. Parallel checking preserves the first diagnostic
    in declaration order, even across worker boundaries. -/
namespace ViveProofs.Diagnostics
open Vive.Surface

private def job (f : α → Except String β) (xs : Array α) (i : Nat) :=
  Task.spawn fun _ => (xs.extract i (i+4)).mapM f

private def enqueue (f : α → Except String β) (xs : Array α) (i : Nat)
    (out : Array (Task (Except String (Array β)))) : Id (ForInStep (Array (Task (Except String (Array β))))) :=
  pure (.yield (out.push (job f xs i)))

private def receive (task : Task (Except String (Array β))) (out : Array β) :
    Except String (ForInStep (Array β)) := do
  return .yield (out ++ (← task.get))

private theorem spawn (f : α → Except String β) (xs : Array α) (is : List Nat) (out) :
    (forIn is out (enqueue f xs)).run.toList = out.toList ++ is.map (job f xs) := by
  induction is generalizing out with
  | nil => simp [Id.run]
  | cons i rest ih =>
    rw [List.forIn_cons]
    simpa [enqueue] using ih (out.push (job f xs i))

private theorem collect (f : α → Except String β) (xs : Array α) (out : Array β) (count start : Nat) :
    forIn ((List.range' start count 4).map (job f xs)) out receive =
      ((xs.extract start (start + 4*count)).mapM f).map (out ++ ·) := by
  induction count generalizing start out with
  | zero =>
    have empty : xs.extract start start = #[] := Array.extract_eq_empty_of_le (by omega)
    simp [empty,Except.map,pure,Except.pure,Functor.map]
  | succ count ih =>
    have seq : xs.extract start (start + 4*(count+1)) =
        xs.extract start (start+4) ++ xs.extract (start+4) (start+4 + 4*count) := by
      rw [Array.extract_append_extract, Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
      congr 1; omega
    rw [seq,Array.mapM_append,List.range'_succ,List.map_cons,List.forIn_cons]
    have answer : (job f xs start).get = (xs.extract start (start+4)).mapM f := rfl
    simp only [receive,answer,bind,Except.bind,pure,Except.pure]
    cases (xs.extract start (start+4)).mapM f <;> simp [ih,Except.map]
    cases (xs.extract (start+4) (start+4 + 4*count)).mapM f <;> rfl

theorem orderedMap_eq (xs : Array α) (f : α → Except String β) : orderedMap xs f = xs.mapM f := by
  rw [orderedMap]
  split
  · rfl
  simp only [bind_pure,pure_bind,Std.Range.forIn_eq_forIn_range']
  let is := List.range' 0 ((xs.size+3)/4) 4
  change forIn (Id.run (forIn is #[] (enqueue f xs))) #[] receive = _
  rw [←Array.forIn_toList,spawn]
  simp only [Array.toList_empty,List.nil_append,is]
  rw [collect,Array.extract_eq_self_of_le (by omega)]
  cases xs.mapM f <;> simp [Except.map]


/-- Position of a diagnostic in an ordered list of checks. A failure
    carries the exact message produced by checking that item. -/
inductive FirstError (f : α → Except String β) : List α → Nat → String → Prop
  | here (error : f a = .error e) : FirstError f (a :: xs) 0 e
  | next (accepted : f a = .ok b) (tail : FirstError f xs n e) : FirstError f (a :: xs) (n+1) e

theorem FirstError.from_prefix (before : List α) (prior : before.mapM f = .ok results) (bad : f x = .error msg) :
    FirstError f (before ++ x :: after) before.length msg := by
  induction before generalizing results with
  | nil => exact .here bad
  | cons a xs ih =>
    rw [List.mapM_cons] at prior
    obtain ⟨_,one,rest⟩ := Vive.Core.Result.bind_ok prior
    obtain ⟨_,ok,_⟩ := Vive.Core.Result.bind_ok rest
    exact .next one (ih ok)

theorem FirstError.item (failure : FirstError f xs n e) :
    ∃ a, xs[n]? = some a ∧ f a = .error e := by
  induction failure with
  | here error => exact ⟨_,rfl,error⟩
  | next accepted tail ih => exact ih

theorem FirstError.prior (failure : FirstError f xs n e) (earlier : i < n) :
    ∃ a b, xs[i]? = some a ∧ f a = .ok b := by
  induction failure generalizing i with
  | here => omega
  | next accepted tail ih =>
    cases i with
    | zero => exact ⟨_,_,rfl,accepted⟩
    | succ i => exact ih (by omega)

theorem FirstError.unique (a : FirstError f xs i x) (b : FirstError f xs j y) : i = j ∧ x = y := by
  induction a generalizing j with
  | here err => cases b <;> simp_all
  | next accepted tail ih =>
    cases b with
    | here err => simp_all
    | next _ later => obtain ⟨rfl,rfl⟩ := ih later; exact ⟨rfl,rfl⟩

theorem list_error_iff (xs : List α) (f : α → Except String β) (e : String) :
    xs.mapM f = .error e ↔ ∃ i, FirstError f xs i e := by
  constructor
  · intro out
    induction xs with
    | nil => cases out
    | cons x xs ih =>
      cases result : f x with
      | error msg =>
        simp [result,bind,Except.bind] at out
        subst msg
        exact ⟨0,.here result⟩
      | ok y =>
        cases rest : xs.mapM f <;> simp [result,rest,bind,Except.bind,pure,Except.pure] at out
        obtain ⟨i,failed⟩ := ih (by rwa [out] at rest)
        exact ⟨_,.next result failed⟩
  · rintro ⟨i,failed⟩
    induction failed with
    | here err => simp [err,bind,Except.bind]
    | next pass _ ih => simp [pass,ih,bind,Except.bind]

/-- Whichever batch finishes first, the error comes from the earliest
    failing input. The reported text survives concurrent collection intact. -/
theorem orderedMap_error_iff (xs : Array α) (f : α → Except String β) (e : String) :
    orderedMap xs f = .error e ↔ ∃ i, FirstError f xs.toList i e := by
  rw [orderedMap_eq, Array.mapM_eq_mapM_toList, ← list_error_iff]
  cases xs.toList.mapM f <;> simp [Functor.map,Except.map]

end ViveProofs.Diagnostics
