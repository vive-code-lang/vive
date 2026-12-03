-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.BankEffects

/-! A formal's forwarding row stays available until its first local
    or inherited write. Each use as an actual argument records the
    corresponding callee and position. -/
namespace ViveProofs.Packages.BankWrites
open Vive.Core BankEffects

def row (xs : Slots) (i : Nat) := xs[i]?.bind Except.toOption

theorem row_iff : row xs i = some v ↔ xs[i]? = some (.ok v) := by
  unfold row
  cases xs[i]? with
  | none => simp
  | some r => cases r <;> simp [Except.toOption]

private theorem set (xs : Slots) (j i : Nat) (why : String) :
    row (xs.set! j (.error why)) i = if i=j then none else row xs i := by
  simp only [row,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  by_cases eq : i=j
  · subst j
    by_cases valid : i < xs.size <;> simp [valid,Except.toOption]
  · simp [eq,Ne.symm eq]

private theorem disabled (xs : Slots) (i : Nat) (no : ¬xs[i]!.isOk) : row xs i = none := by
  unfold row
  by_cases valid : i < xs.size
  · rw [getElem!_pos xs i valid] at no
    simp only [Array.getElem?_eq_getElem valid]
    cases h : xs[i] <;> simp [h,Except.isOk,Except.toBool,Except.toOption] at *
  · rw [Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt valid)]; rfl

private theorem wrote (body : Array Line) (pc j i : Nat) (xs : Slots) (bound : i < arity) :
    row (localWrite body arity pc xs j) i = if i=j then none else row xs i := by
  unfold localWrite
  by_cases eq : i=j
  · subst j
    simp only [if_true,bound,decide_true,Bool.true_and]
    split
    · simp only [set,if_true]
    · rename_i no; exact disabled xs i no
  · rw [if_neg eq]
    split
    · simp only [set,if_neg eq]
    · rfl

private theorem marks {step : Slots → Nat → Slots} (i : Nat) (writes : List Nat) (xs : Slots)
    (hit : ∀ j r, row (step r j) i = if i=j then none else row r i) :
    row (writes.foldl step xs) i = if i ∈ writes then none else row xs i := by
  induction writes generalizing xs with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons,ih,hit]
    by_cases used : i ∈ js <;> simp [used]

theorem seeded (bound : i < arity) : row (initial arity imports) i = if i ∈ imports then none else some [] := by
  unfold initial
  rw [marks i imports _ (fun j r => set r j i _)]
  simp [row,bound,Except.toOption]

def targets (callee : ProcInstance) (args : List (Nat × Nat)) (i : Nat) : List Formal :=
  args.filterMap fun (actual,j) => if actual=i then some (callee,j) else none

private theorem argument (bound : i < arity) (xs : Slots) (callee : ProcInstance) (n j : Nat) :
    row (pass arity callee xs (n,j)) i =
      if n=i then (row xs i).map ((callee,j) :: ·) else row xs i := by
  by_cases eq : n=i
  · subst n
    simp only [row,pass,bound,if_true,Array.getElem?_modify]
    cases xs[i]? with
    | none => rfl
    | some v => cases v <;> rfl
  · by_cases inside : n < arity <;> simp [row,pass,inside,Array.getElem?_modify,eq]

private theorem arguments (bound : i < arity) (args : List (Nat × Nat)) (xs : Slots) :
    row (args.foldl (pass arity callee) xs) i = (row xs i).map ((targets callee args i).reverse ++ ·) := by
  induction args generalizing xs with
  | nil => simp [targets]
  | cons v vs ih =>
    obtain ⟨n,j⟩ := v
    rw [List.foldl_cons,ih,argument bound]
    by_cases same : n=i <;> cases row xs i <;> simp [targets,same,List.append_assoc]

def peers (i : Nat) : Instr → List Formal
  | .step (.call n ts args _) .. => targets ⟨n,ts⟩ args.zipIdx i
  | _ => []

theorem observe_iff (bound : i < arity) (body) (xs : Slots) (ins : Instr) (pc : Nat) :
    row (observe body arity xs (ins,pc)) i = if i ∈ writes arity ins then none
      else (row xs i).map ((peers i ins).reverse ++ ·) := by
  have w := marks i (writes arity ins) xs (fun j r => wrote body pc j i r bound)
  unfold observe peers
  dsimp only
  split
  · rw [arguments bound,w]
    split <;> rfl
  · simpa using w

end ViveProofs.Packages.BankWrites
