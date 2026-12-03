-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Execution
import Vive.Core.Reference.Interleaving.Hosted

/-! # Actor lookup through a launch, return or join

    An actor path grows at its right end. In the effect checker
    the left child has suffix true and the right child false.
    The scheduler records the opposite convention. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

namespace Actors
variable {C : Type} {xs : Actors C} {s : Progress.World C}

@[simp] theorem lookup_cons {a : Actor} {c : Cursor C} : ((a,c)::xs).lookup i = if i = a then some c else xs.lookup i := by
  rw [List.lookup_cons]
  split <;> simp_all

theorem lookup_set (hit : xs.lookup who = some old) (cur : Cursor C) (i) :
    (Progress.setActor who cur xs).lookup i = if i = who then some cur else xs.lookup i := by
  induction xs with
  | nil => contradiction
  | cons pair tail ih =>
    obtain ⟨j,c⟩ := pair
    by_cases sel : who = j
    · subst j
      by_cases keys : i = who <;> simp [Progress.setActor,lookup_cons,keys]
    · simp only [lookup_cons,beq_iff_eq,sel,↓reduceIte] at hit
      by_cases keys : i = j
      · subst i
        simp [Progress.setActor,lookup_cons,sel,Ne.symm sel]
      · simp [Progress.setActor,lookup_cons,sel,keys,ih hit]

theorem update (hit : s.actors.lookup who = some old) (cur : Cursor C) (i) :
    (Progress.update s who cur).actors.lookup i = if i = who then some cur else s.actors.lookup i :=
  lookup_set hit cur i

theorem updated (hit : s.actors.lookup who = some old) (cur : Cursor C) :
    (Progress.update s who cur).actors.lookup who = some cur := by rw [update hit]; simp

theorem replace (xs : Actors C) (who a b) :
    Progress.setActor who b (Progress.setActor who a xs) = Progress.setActor who b xs := by
  induction xs with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨j,c⟩ := pair
    by_cases sel : who = j <;> simp [Progress.setActor,sel,ih]

private theorem filter (xs : Actors C) (keep : Actor → Bool) (i) :
    (xs.filter fun p => keep p.1).lookup i = if keep i then xs.lookup i else none := by
  induction xs with
  | nil => simp
  | cons pair tail ih =>
    obtain ⟨j,c⟩ := pair
    cases stay : keep j <;> simp only [List.filter_cons,stay,Bool.false_eq_true,↓reduceIte,lookup_cons,ih]
    all_goals by_cases sel : i = j <;> simp [sel,stay]

theorem own (who : Actor) (b : Bool) : who ≠ who ++ [b] := by
  intro h
  have := congrArg List.length h
  simp at this

theorem spawn (hit : s.actors.lookup who = some old) (parent l r : C) (i) :
    (Progress.spawn s who parent l r).actors.lookup i =
      if i = who ++ [true] then some (.run l) else if i = who ++ [false] then some (.run r)
      else if i = who then some (.join parent) else s.actors.lookup i := by
  simp [Progress.spawn,lookup_cons,update hit]

theorem resume (hit : s.actors.lookup who = some old) (next : C) (i) :
    (Progress.resume s who next).actors.lookup i = if i = who then some (.run next)
      else if i = who ++ [true] ∨ i = who ++ [false] then none else s.actors.lookup i := by
  let keep := fun id : Actor => id != who ++ [true] && id != who ++ [false]
  let xs := s.actors.filter fun p => keep p.1
  have retains : xs.lookup who = some old := by
    simp only [xs,filter]
    simp [keep,own,hit]
  change (Progress.setActor who (.run next) xs).lookup i = _
  rw [lookup_set retains]
  simp only [xs,filter]
  by_cases l : i = who ++ [true] <;> by_cases r : i = who ++ [false] <;>
    simp [keep,l,r]

end Actors

end ViveProofs.Concurrency.Blocking
