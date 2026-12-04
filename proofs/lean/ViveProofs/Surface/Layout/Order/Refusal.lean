-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Order.Cycles

/-! First-error behavior of both phases. Invalid by-value leaves
    are reported while indexing. A legal graph with a cycle reports
    its first declaration lacking a finite layout. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

private def fault : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

private theorem fault_iff {r : Except ε α} : r = .error e ↔ fault r = some e := by cases r <;> simp [fault]

private theorem first_fault (step : β → α → Except ε β) (err : α → Option ε)
    (each : ∀ acc x, fault (step acc x) = err x) (xs : List α) (s : β) :
    fault (xs.foldlM step s) = xs.findSome? err := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.findSome?_cons,←each s x]
    cases eq : step s x with
    | error _ => rfl
    | ok t => exact ih t

def problem (e : TypeEnv) (n : String) (t : Ty) :=
  if allowed e t then none else some (leafError n t)

def firstIssue (e : TypeEnv) (k : String) := (children e k).toList.findSome? (problem e k)

private theorem edge_issue (ps t) : fault (edge e n ps t) = problem e n t := by
  unfold edge problem allowed
  cases aggregate e t <;> cases e.isScalar t <;> cases e.isResource t <;> rfl

private theorem declare_issue (q k) : fault (declare e q k) = firstIssue e k := by
  unfold declare firstIssue
  rw [←Array.foldlM_toList,←first_fault (edge e k) (problem e k) edge_issue _ (q.parents,0)]
  cases (children e k).toList.foldlM (edge e k) (q.parents,0) with
  | error _ => rfl
  | ok p => cases p; rfl

def rejection (e : TypeEnv) := (names e).findSome? (firstIssue e)

private theorem indexing (e : TypeEnv) : fault (index (valueTypes e)) = rejection e :=
  first_fault (declare (valueTypes e)) _ declare_issue (names e) {}

theorem malformed (h : rejection e = some problem_) : layoutValues e = .error problem_ := by
  have fail := fault_iff.mpr ((indexing e).trans h)
  rw [layoutValues,fail]
  rfl

theorem valid_iff : Admissible e ↔ rejection e = none := by
  change Admissible (valueTypes e) ↔ _
  rw [←index_iff,←indexing]
  cases index (valueTypes e) <;> simp [fault]

structure Refused (e : TypeEnv) (issue : Rejection) (name : String) : Prop where
  at_ : Vertex e name
  reason : issue = cycleError name
  cycle : Cyclic e name
  first : ∃ idx xs last q, index (valueTypes e) = .ok idx ∧ Closure e idx xs last q ∧
    q.pending.keys.find? (!last.layouts.contains ·) = some name

theorem refused_iff (nd : Distinct e) : layoutValues e = .error issue ↔
    rejection e = some issue ∨ ∃ n, Refused e issue n := by
  constructor
  · intro err
    cases built : index (valueTypes e) with
    | error problem_ =>
      rw [layoutValues,built] at err
      cases Except.error.inj err
      exact .inl ((indexing _).symm.trans (fault_iff.mp built))
    | ok idx =>
      obtain ⟨xs,last,q,c⟩ := closure (index_model built) nd
      have run := c.walk.run_eq
      rw [layoutValues,built] at err
      simp only [bind,Except.bind,run] at err
      cases failed : finish q.pending last.layouts <;> rw [failed] at err
      next name =>
        obtain ⟨here,no⟩ := finish_missing failed
        have key := (c.state.keyed name).mp here
        have cycle : Cyclic e name := cyclic_iff.mpr (fun a => no ((c.cache _).mpr ⟨key,a⟩))
        refine .inr ⟨name,key,(Except.error.inj err).symm,cycle,idx,xs,last,q,built,c,?_⟩
        rw [finish_result] at failed
        cases eq : q.pending.keys.find? (!last.layouts.contains ·) <;> rw [eq] at failed
        · cases failed
        · exact congrArg some (Except.error.inj failed)
      next => cases err
  · rintro (bad|⟨_,_,rfl,_,idx,_,_,_,built,c,hit⟩)
    · exact malformed bad
    rw [layoutValues,built]
    simp only [bind,Except.bind,c.walk.run_eq,finish_result,hit]
    rfl

/-- With legal leaves, rejection identifies a declaration leading to a
    by-value cycle, even if the declaration itself is unused. -/
theorem cycle_report (nd : Distinct e) (valid : Admissible e) (cycle : Path e k k) :
    ∃ n, Refused e (cycleError n) n ∧ layoutValues e = .error (cycleError n) := by
  cases eq : layoutValues e with
  | ok _ => exact ((acyclic_iff nd).mp ⟨_,eq⟩ |>.2 k cycle).elim
  | error r =>
    rcases (refused_iff nd).mp eq with bad|⟨n,why⟩
    · rw [valid_iff.mp valid] at bad; cases bad
    have eqn := why.reason
    subst r
    exact ⟨n,why,rfl⟩

end ViveProofs.Surface.Layout.Order
