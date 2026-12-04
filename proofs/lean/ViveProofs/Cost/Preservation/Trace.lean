-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Preservation.Schedule

/-! The exact history of the preservation solver with its own reverse index. -/
namespace ViveProofs.Cost.Preservation

open Vive.Core CallFrame

/-- One pop of the worklist. The old plan identifies the configuration
    inspected by the preservation test. -/
structure Visit where
  plan : Plan
  key : Claim
  pending : Nat
  removed : Bool

abbrev History := List Visit

/-- An execution whose terminal scan finds no invalid key. -/
inductive Run (lookup : Bodies) (work : List Formal) : Plan → Queue → History → Plan → Prop where
  | finish (ready : plan.toList.find? (fun k => !checks lookup plan k) = none) :
      Run lookup work plan ([],queued) [] plan
  | keep (valid : ¬Bad lookup plan k) (rest : Run lookup work plan (todo,queued.erase k) history final) :
      Run lookup work plan (k::todo,queued) (⟨plan,k,todo.length+1,false⟩::history) final
  | drop (invalid : Bad lookup plan k) (rest : Run lookup work (plan.erase k) (nextQueue lookup work k todo queued) history final) :
      Run lookup work plan (k::todo,queued) (⟨plan,k,todo.length+1,true⟩::history) final

theorem Run.result (h : Run lookup work plan q history out) : solve lookup (parents lookup work) plan q.1 q.2 = out := by
  induction h with
  | finish ready => rw [solve,ready]
  | keep valid rest ih => unfold Bad at valid; rw [solve,dif_neg valid]; exact ih
  | drop invalid rest ih => unfold Bad at invalid; rw [solve,dif_pos invalid]; exact ih

theorem Run.unique (h : Run lookup work plan q xs out) (t : Run lookup work plan q ys other) : xs = ys := by
  induction h generalizing ys other with
  | finish _ => cases t; rfl
  | keep ok _ ih | drop ok _ ih =>
    cases t <;> try contradiction
    rename_i _ next_
    rw [ih next_]

theorem solve_trace (fixed : Scheduled lookup work plan (todo,queued)) :
    ∃ trace, Run lookup work plan (todo,queued) trace (solve lookup (parents lookup work) plan todo queued) := by
  fun_induction solve lookup (parents lookup work) plan todo queued
  · rename_i ready
    rw [solve,ready]
    exact ⟨[],.finish ready⟩
  · rename_i bad _
    rw [fixed.finish] at bad
    contradiction
  · rename_i bad next ih
    rw [solve,dif_pos bad]
    obtain ⟨path,h⟩ := ih fixed.drop
    exact ⟨_,.drop bad h⟩
  · rename_i ok ih
    rw [solve,dif_neg ok]
    obtain ⟨path,h⟩ := ih (fixed.keep ok)
    exact ⟨_,.keep ok h⟩

abbrev claims (work : List Formal) := work.flatMap exits

abbrev ResultOf (lookup : Bodies) (work : List Formal) (trace : History) (plan : Plan) :=
  Run lookup work (.ofList (claims work)) (claims work,.ofList (claims work)) trace plan

/-- Discovery starts a queue whose terminal scan accepts every remaining claim. -/
theorem traced (run : discovery lookup needs = .ok work) : ∃ trace, ResultOf lookup work trace (inferFrom lookup needs) := by
  by_cases empty : needs.isEmpty
  · have no : needs = [] := List.isEmpty_iff.mp empty
    subst needs
    have nil_ : work = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k mem
      have h := ((Vive.Analysis.Reachable.reachableFromRoots_exact run).2.1 _).mp mem
      clear mem
      induction h with
      | root m => contradiction
      | step _ _ _ ih => exact ih
    subst work
    exact ⟨[],.finish (by simp)⟩
  have once := (Vive.Analysis.Reachable.reachableFromRoots_exact run).1
  simpa only [inferFrom,if_neg empty,run,Except.toOption,Option.getD_some] using solve_trace (lookup:=lookup) (initial once)

end ViveProofs.Cost.Preservation
