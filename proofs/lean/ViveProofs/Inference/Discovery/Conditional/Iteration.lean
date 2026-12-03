-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Steps

/-! Maintain the worklist obligations across one production
    scan. Each declaration is queued or its clauses have
    already produced their facts and recorded their readers. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

theorem run_empty (h : work.todo = []) : run ds ctx work = ctx.forest := by
  rw [run.eq_def]
  split <;> simp_all

theorem run_cons (h : work.todo = i :: rest) :
    run ds ctx work = run ds (advance ds ctx work i rest h).toData (advance ds ctx work i rest h).pending.queue := by
  rw [run.eq_def]
  split
  · simp_all
  · rename_i j js found
    obtain ⟨rfl, rfl⟩ := List.cons.inj (h.symm.trans found)
    rfl

namespace Conditional

open Watching (start)

def selected (ds : Array Decl) (rules : Rules) (i : Nat) := (ds[i]?.map rules).getD []

theorem Satisfies.selected (holds : Satisfies m ds rules) (i : Nat) : Holds m (selected ds rules i) := by
  by_cases b : i < ds.size
  · simpa [Conditional.selected,b] using holds ds[i] (Array.getElem_mem b)
  · simp [Conditional.selected,getElem?_neg ds i b,Holds]

structure Scans (lang : Language) (n : Nat) (decls : Array Decl) (rules : Rules) : Prop where
  scope : ∀ d ∈ decls, Scoped n (rules d)
  body : ∀ {old} (q : Snapshot old), language q = lang → n ≤ width q → bounded q → q.locals = {} →
    ∀ i (h : i < decls.size), Step n q (visit decls i q).2 (rules decls[i])

theorem Scans.turn (spec : Scans lang n ds rules) (ctx : Data) (same : language ctx = lang)
    (size : n ≤ width ctx) (bound : bounded ctx) (clean : ctx.deferred = {}) (todo : work.todo = i :: rest) :
    Step n (start ctx work i rest todo) (PrivateInputs.advance ds ctx work i rest todo) (selected ds rules i) := by
  let q := start ctx work i rest todo
  let z := (visit ds i q).2
  have step : Step n q z (selected ds rules i) := by
    by_cases b : i < ds.size
    · simpa [selected,b] using spec.body q same size bound rfl i b
    · have skipped : z = q := by unfold z visit; rw [getElem!_neg ds i b]; rfl
      rw [skipped]
      simpa [selected,getElem?_neg ds i b] using Step.skip (q := q) size bound
  have old : z.deferred = ctx.deferred.erase i := step.growth.replacements
  change Step n q (finishScan z) _
  simpa [finishScan,old,clean] using step

theorem Accounted.turn {ctx : Data} (h : Accounted ds rules ctx.forest work) (todo : work.todo = i :: rest)
    (scope : ∀ d ∈ ds, Scoped n (rules d)) (ready : Watching.Ready n ctx.forest work)
    (step : Step n (start ctx work i rest todo) z (selected ds rules i))
    (current : Done z.forest z.pending.queue i (selected ds rules i)) :
    Accounted ds rules z.forest z.pending.queue := by
  intro j b
  by_cases e : j = i
  · subst j
    exact .inr (by simpa [selected,b] using current)
  rcases h j b with queued | done_
  · rw [todo,List.mem_cons] at queued
    exact .inl (step.growth.todo (queued.resolve_left e))
  · have here := (ready.pop todo).flags
    exact .inr (Done.later step.growth here step.extent (scope _ (Array.getElem_mem b)) (done_.pop todo e))

end Conditional

end ViveProofs.Inference.Discovery
