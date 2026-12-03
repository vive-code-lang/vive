-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admission
import ViveProofs.Packages.Declarations.Order

/-! The loader compares a repeat against the first serialized row
    of that name. Fresh rows retain their source order. -/
namespace ViveProofs.Packages.Declarations
open Vive.Core
open Lean (ToJson toJson)
open Vive.Compiler.Package (unionBy)
variable {α : Type} {key : α → String}

private abbrev State (α : Type) := MProd (Array α) (Std.HashMap String α)
private def put (s : State α) (key : α → String) (x : α) : State α := ⟨s.fst.push x,s.snd.insert (key x) x⟩
private def Memory (key : α → String) (seen : List α) (s : State α) := ∀ n, s.snd[n]? = find key seen n

private theorem previous (h : Memory key prior s) (seen : find key prior (key x) = some y) :
    Memory key (prior++[x]) s := by
  intro n
  rw [snoc,h n]
  by_cases use_ : key x = n
  · subst n; simp [seen]
  · simp [use_]

private theorem saved (h : Memory key prior s) (none_ : find key prior (key x) = none) :
    Memory key (prior++[x]) (put s key x) := by
  intro n
  rw [snoc]
  simp only [put,Std.HashMap.getElem?_insert,h n]
  by_cases use_ : key x = n
  · subst n; simp [none_]
  · simp [use_]

variable [ToJson α]

def Consistent (key : α → String) (prior : List α) : List α → Prop
  | [] => True
  | x :: more =>
    (∀ first, find key prior (key x) = some first → toJson first == toJson x) ∧ Consistent key (prior++[x]) more

private def next (key : α → String) (x : α) (s : State α) : Result (ForInStep (State α)) :=
  match s.snd[key x]? with
  | some old =>
    if toJson old == toJson x then .ok (.yield s) else .error s!"conflicting package declaration '{key x}'"
  | _ => .ok (.yield (put s key x))

private def read (key : α → String) (items : List α) (s : State α) : Result (List α) := do
  let ⟨out,_⟩ ← forIn items s (next key)
  return out.toList

private theorem extend (ok : next key x s = .ok (.yield state)) : read key (x::xs) s = read key xs state := by
  rw [read,List.forIn_cons,ok]
  rfl

private theorem stop (err : next key x s = .error e) : read key (x::xs) s = .error e := by
  rw [read,List.forIn_cons,err]; rfl

private theorem loop (ok : Memory key prior s) :
    read key xs s = .ok out ↔ Consistent key prior xs ∧ out = s.fst.toList ++ fresh key prior xs := by
  induction xs generalizing s prior with
  | nil =>
    cases s
    change Except.ok _ = Except.ok out ↔ _
    simp [Consistent,fresh,eq_comm]
  | cons x xs ih =>
    cases seen : find key prior (key x)
    · have did : next key x s = .ok (.yield (put s key x)) := by simp [next,ok _,seen]
      rw [extend did,ih (saved ok seen)]
      simp [Consistent,seen,fresh,put]
    · rename_i y
      by_cases same : toJson y == toJson x
      · have did : next key x s = .ok (.yield s) := by simp [next,ok _,seen,same]
        rw [extend did,ih (previous ok seen)]
        simp [Consistent,seen,fresh,same]
      · have err : next key x s = .error s!"conflicting package declaration '{key x}'" := by
          simp [next,ok _,seen,same]
        rw [stop err]
        simp [Consistent,seen,same]

theorem merged : unionBy xs key = .ok ys ↔ Consistent key [] xs ∧ ys = ordered key xs := by
  change read key xs ⟨#[],{}⟩ = .ok ys ↔ _
  exact loop (by simp [Memory,find])

end ViveProofs.Packages.Declarations
