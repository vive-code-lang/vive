-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Workers
import Vive.Analysis.Worklist

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency Vive.Surface.Concurrency.WorkerGraph
open Vive.Analysis.Worklist

def children (fn : CheckedFunction) (edit : Bool) := fn.calls.toList.map (caller fn edit)

theorem scheduled (todo : Array TaskCall) (fn edit) :
    (enqueue todo fn edit).toList = todo.toList ++ children fn edit := by
  unfold enqueue children
  rw [← Array.foldl_toList,← List.foldl_map (f := caller fn edit),List.foldl_push]
  simp

def pending (todo : Array TaskCall) (i : Nat) := todo.toList.drop i

theorem head (lt : i < todo.size) : pending todo i = todo[i] :: pending todo (i+1) := by
  have h := List.drop_eq_getElem_cons (show i < todo.toList.length by simpa using lt)
  simpa only [pending,Array.getElem_toList] using h

theorem appended (lt : i ≤ todo.size) : pending (enqueue todo fn edit) i = pending todo i ++ children fn edit := by
  unfold pending
  rw [scheduled, List.drop_append_of_le_length (by simpa using lt)]

/-- Reference FIFO order. Each occurrence carries the source location used
    if its worker has no body. Access mode is part of the visited key. -/
def visit (table : Index) (inspect : Check) (request : TaskCall) (todo : List TaskCall) (seen : Seen) :
    Except String (List TaskCall × Seen) := do
  if seen.contains (key request) then return (todo,seen)
  let some f := table[request.1]? | missing request
  inspect request f
  return (todo ++ children f (key request).2,seen.insert (key request))

/-- The array cursor implements exactly the FIFO visitor, including its
    first failing diagnostic. The production traversal is total. -/
theorem execution (table : Index) (inspect : Check) (todo : Array TaskCall) (cursor : Nat) (seen : Seen) :
    ∃ trace, Run (visit table inspect) (pending todo cursor) seen trace (walk table inspect todo cursor seen) := by
  induction todo,cursor,seen using walk.induct table with
  | case1 todo i seen lt c known ih =>
    dsimp only [c] at *
    unfold walk
    simp only [dif_pos lt,dif_pos known]
    rw [head lt]
    obtain ⟨_,tail⟩ := ih
    refine ⟨_,.step ?_ tail⟩
    simp [visit,pure,Except.pure,known]
  | case2 todo i seen lt c fresh missing_ =>
    dsimp only [c] at *
    unfold walk
    simp only [dif_pos lt,dif_neg fresh]
    split
    · rw [head lt]
      refine ⟨_,.failed ?_⟩
      simp [visit,fresh,missing_,missing,failAt,Bind.bind,Except.bind,pure,Except.pure]
    · rename_i hit
      rw [missing_] at hit
      cases hit
  | case3 todo i seen lt c fresh fn found _ ih =>
    dsimp only [c] at *
    unfold walk
    simp only [dif_pos lt,dif_neg fresh]
    split
    · rename_i hit
      rw [found] at hit
      cases hit
    rename_i got there
    have eq := Option.some.inj (there.symm.trans found)
    subst got
    rw [head lt]
    cases verdict : inspect todo[i] fn with
    | error e =>
      simp only [verdict, Bind.bind, Except.bind]
      exact ⟨_,.failed (by simp [visit,pure,Except.pure,fresh,found,verdict, Bind.bind,Except.bind])⟩
    | ok _ =>
      simp only [verdict, Bind.bind, Except.bind]
      obtain ⟨_,tail⟩ := ih
      rw [appended (by omega)] at tail
      refine ⟨_,.step ?_ tail⟩
      simp [visit,pure,Except.pure,fresh,found,verdict, Bind.bind,Except.bind]
  | case4 todo i seen stop =>
    unfold walk
    simp only [dif_neg stop]
    have done_ : pending todo i = [] := by
      apply List.drop_eq_nil_of_le
      simpa using Nat.le_of_not_gt stop
    rw [done_]
    exact ⟨_,.empty⟩

theorem walk_eq (table : Index) (inspect : Check) (todo cursor seen) :
    walk table inspect todo cursor seen = run (pending todo cursor) seen (visit table inspect) := by
  obtain ⟨_,path⟩ := execution table inspect todo cursor seen
  exact path.result.symm

end ViveProofs.Scheduling.Workers
