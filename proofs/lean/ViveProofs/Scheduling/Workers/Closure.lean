-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Traversal

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency Vive.Surface.Concurrency.WorkerGraph
open Vive.Analysis.Worklist

abbrev Admission := CheckedFunction → Bool → Prop

/-- The first requesting location can change the diagnostic. Successful
    admission is a property of the selected worker and its access mode. -/
def Implements (check : Check) (admit : Admission) :=
  ∀ req fn, check req fn = .ok () ↔ admit fn (key req).2

/-- A chain of indexed worker calls carries the initial access mode. -/
inductive Chain (table : Index) (root : Key) : Key → Prop where
  | here : Chain table root root
  | callee (parent : Chain table root k) (lookup : table[k.1]? = some fn) (edge : n ∈ fn.calls) :
      Chain table root (n,k.2)

theorem Chain.mode (path : Chain table root k) : k.2 = root.2 := by
  induction path with
  | here => rfl
  | callee _ _ _ ih => exact ih

theorem Chain.trans (x : Chain table a b) (y : Chain table b c) : Chain table a c := by
  induction y with
  | here => exact x
  | callee _ get edge ih => exact .callee ih get edge

def Needed (table : Index) (roots : Array TaskCall) (k : Key) := ∃ r ∈ roots, Chain table (key r) k

theorem Needed.seed (h : req ∈ roots) : Needed table roots (key req) := ⟨req,h,.here⟩

theorem Needed.callee (parent : Needed table roots k) (lookup : table[k.1]? = some fn) (edge : n ∈ fn.calls) :
    Needed table roots (n,k.2) := by
  obtain ⟨req,mem,path⟩ := parent
  exact ⟨req,mem,.callee path lookup edge⟩

def Accepted (table : Index) (admit : Admission) (k : Key) :=
  ∃ fn, table[k.1]? = some fn ∧ admit fn k.2

def Closed (table : Index) (admit : Admission) (roots : Array TaskCall) :=
  ∀ k, Needed table roots k → Accepted table admit k

theorem visit_iff (checked : Implements inspect admit) (table : Index) :
    visit table inspect req todo seen = .ok (remaining,next) ↔
      (key req ∈ seen ∧ remaining = todo ∧ next = seen) ∨
        (key req ∉ seen ∧ ∃ f, table[req.1]? = some f ∧ admit f (key req).2 ∧
          remaining = todo ++ children f (key req).2 ∧ next = seen.insert (key req)) := by
  unfold visit
  by_cases prev : seen.contains (key req)
  · simp [pure,Except.pure,prev,Std.HashSet.mem_iff_contains,eq_comm]
  cases get : table[req.1]? with
  | none => simp [prev,missing,failAt,Std.HashSet.mem_iff_contains]
  | some fn =>
    simp only [←checked req]
    cases run : inspect req fn <;> simp [pure,Except.pure,run,prev,Std.HashSet.mem_iff_contains,eq_comm,Bind.bind,Except.bind]

theorem possible (ok : Implements inspect admit) (accepted : Accepted table admit (key req)) :
    ∃ next done_, visit table inspect req todo seen = .ok (next,done_) := by
  by_cases found : key req ∈ seen
  · exact ⟨_,_,(visit_iff ok table).mpr (.inl ⟨found,rfl,rfl⟩)⟩
  obtain ⟨f,hit,allowed⟩ := accepted
  exact ⟨_,_,(visit_iff ok table).mpr (.inr ⟨found,f,hit,allowed,rfl,rfl⟩)⟩

private structure Complete (permits : Admission) (table : Index) (pending : List TaskCall) (seen done_ : Seen) : Prop where
  retained : ∀ k ∈ seen, k ∈ done_
  included : ∀ r ∈ pending, key r ∈ done_
  fresh : ∀ k ∈ done_, k ∉ seen → ∃ f, table[k.1]? = some f ∧ permits f k.2 ∧ ∀ n ∈ f.calls, (n,k.2) ∈ done_

private theorem completed (check : Implements inspect permits)
    (run : Run (visit table inspect) requests seen path out) (ok : out = .ok done_) :
    Complete permits table requests seen done_ := by
  induction run with
  | empty => cases ok; exact ⟨by simp,by simp,by simp_all⟩
  | failed => cases ok
  | @step r todo seen pending next _ _ act _ ih =>
    have tail := ih ok
    rcases (visit_iff check table).mp act with ⟨known,rfl,rfl⟩ | ⟨_,f,found,valid,rfl,rfl⟩
    · refine ⟨tail.retained,?_,tail.fresh⟩
      intro req mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact tail.retained _ known
      · exact tail.included _ rest
    · refine ⟨fun k mem => tail.retained k (by simp [mem]),?_,?_⟩
      · intro req mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact tail.retained _ (by simp)
        · exact tail.included _ (List.mem_append_left _ rest)
      · intro k mem fresh
        by_cases same : key r = k
        · subst k
          refine ⟨f,found,valid,?_⟩
          intro n inCalls
          have hit : caller f (key r).2 n ∈ children f (key r).2 :=
            List.mem_map.mpr ⟨_,Array.mem_toList.mpr inCalls,rfl⟩
          exact tail.included _ (List.mem_append_right _ hit)
        · exact tail.fresh _ mem (by simp [fresh,same])

private theorem Complete.reached (res : Complete permits table roots.toList {} done_) (node : Needed table roots k) :
    k ∈ done_ := by
  obtain ⟨req,mem,path⟩ := node
  induction path with
  | here => exact res.included _ (Array.mem_toList.mpr mem)
  | callee _ found call parent =>
    obtain ⟨_,eq,_,edges⟩ := res.fresh _ parent (by simp)
    cases Option.some.inj (eq.symm.trans found)
    exact edges _ call

private theorem Complete.closed (res : Complete permits table roots.toList {} done_) : Closed table permits roots := by
  intro k path
  obtain ⟨fn,found,valid,_⟩ := res.fresh k (res.reached path) (by simp)
  exact ⟨fn,found,valid⟩

private theorem succeeds (spec : Implements inspect permits) (all : Closed table permits roots)
    (trace : Run (visit table inspect) todo seen steps result)
    (frontier : ∀ req ∈ todo, Needed table roots (key req)) (known : ∀ k ∈ seen, Needed table roots k) :
    ∃ out, result = .ok out ∧ ∀ k ∈ out, Needed table roots k := by
  induction trace with
  | empty => exact ⟨_,rfl,known⟩
  | @failed req tail state _ refusal =>
    obtain ⟨_,_,ok⟩ := possible (todo := tail) (seen := state) spec (all _ (frontier req (.head _)))
    rw [refusal] at ok
    cases ok
  | @step req tail before todo after _ _ act _ ih =>
    have next := frontier req (.head _)
    rcases (visit_iff spec table).mp act with ⟨_,rfl,rfl⟩ | ⟨_,fn,found,_,rfl,rfl⟩
    · exact ih (fun r mem => frontier r (.tail _ mem)) known
    · refine ih ?_ ?_
      · intro r mem
        rcases List.mem_append.mp mem with inRest | child
        · exact frontier _ (.tail _ inRest)
        · obtain ⟨n,called,rfl⟩ := List.mem_map.mp child
          have step := Needed.callee next found (Array.mem_toList.mp called)
          exact step
      · intro k mem
        rcases Std.HashSet.mem_insert.mp mem with same | earlier
        · rwa [←beq_iff_eq.mp same]
        · exact known _ earlier

theorem accepts (spec : Implements inspect permits) (table : Index) (roots : Array TaskCall) :
    (∃ seen, walk table inspect roots 0 {} = .ok seen) ↔ Closed table permits roots := by
  obtain ⟨_,run⟩ := execution table inspect roots 0 {}
  constructor
  · rintro ⟨_,result⟩
    exact (completed spec run result).closed
  · intro valid
    obtain ⟨seen,ok,_⟩ := succeeds spec valid run (fun _ mem => .seed (Array.mem_toList.mp mem)) (by simp)
    exact ⟨seen,ok⟩

theorem visits (spec : Implements inspect permits) (ok : walk table inspect roots 0 {} = .ok seen) :
    ∀ k, k ∈ seen ↔ Needed table roots k := by
  obtain ⟨_,run⟩ := execution table inspect roots 0 {}
  have go := completed spec run ok
  obtain ⟨done_,eq,only⟩ := succeeds spec go.closed run (fun _ mem => .seed (Array.mem_toList.mp mem)) (by simp)
  cases Except.ok.inj (ok.symm.trans eq)
  exact fun k => ⟨only k,go.reached⟩

end ViveProofs.Scheduling.Workers
