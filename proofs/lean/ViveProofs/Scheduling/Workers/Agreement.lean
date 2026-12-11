-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Authority
import ViveProofs.Scheduling.Workers.Traversal

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency
open Effects (typeView bodyView)

/-- The annotation of resident loans happens after task admission.
    Payloads and captures depend on the nominal fields and binding sites. -/
theorem copyable_view : copyable (typeView env) = copyable env := by with_unfolding_all rfl

theorem checkViews_view :
    checkViews (typeView env) (bodyView fn) = checkViews env fn := by with_unfolding_all rfl

theorem partition_types : partition (typeView env) = partition env := by with_unfolding_all rfl

theorem partitionCaptures_types :
    partitionCaptures (typeView env) = partitionCaptures env := by with_unfolding_all rfl

theorem pureExpr_view : pureExpr (typeView env) (bodyView fn) = pureExpr env fn := by with_unfolding_all rfl

theorem pureBlock_view : pureBlock (typeView env) (bodyView fn) = pureBlock env fn := by with_unfolding_all rfl

theorem checkScope_view : checkScope (typeView env) (bodyView fn) = checkScope env fn := by with_unfolding_all rfl

/-- The function table visible to task validation, with the inferred
    effects intact. -/
def taskView (fn : CheckedFunction) := {bodyView fn with effects := fn.effects}

theorem same_tasks (same : Effects.Same m out) : m.functions.map taskView = out.functions.map taskView := by
  let restore (row : CheckedFunction × Array String) := {row.1 with effects := row.2}
  have eq := congrArg (Array.map restore) same.2
  simp only [Array.map_map] at eq
  exact eq

def taskModule (m : CheckedModule) : CheckedModule :=
  { types := typeView m.types, functions := m.functions.map taskView }

theorem same_module (same : Effects.Same m out) : taskModule m = taskModule out := by
  simp [taskModule,same_tasks same,same.1]

theorem checkWorker_view :
    checkWorker (typeView env) call (taskView fn) = checkWorker env call fn := by with_unfolding_all rfl

theorem roots_view : taskRoots (taskModule m) = taskRoots m := by
  unfold taskRoots taskModule
  simp only [←Array.forIn_toList,Array.toList_map,List.forIn_map]
  simp only [taskView,bodyView]
  with_unfolding_all rfl

open WorkerGraph

private def insertRow (t : Index) (f : CheckedFunction) := t.insert f.decl.name.text f

private theorem mapped {name : String} (xs : List CheckedFunction) (l r : Index)
    (before : l[name]? = r[name]?.map taskView) :
    ((xs.map taskView).foldl insertRow l)[name]? = (xs.foldl insertRow r)[name]?.map taskView := by
  induction xs generalizing l r with
  | nil => exact before
  | cons f xs ih =>
    apply ih
    simp only [insertRow,Std.HashMap.getElem?_insert]
    have key : (taskView f).decl = f.decl := rfl
    rw [key]
    split
    · rfl
    · exact before

private theorem lookup {name : String} : (index (taskModule m))[name]? = (index m)[name]?.map taskView := by
  unfold index taskModule checkedIndex
  simp only [←Array.foldl_toList,Array.toList_map]
  exact mapped _ _ _ (by simp)

private theorem visit_view :
    visit (index (taskModule m)) (checkWorker (taskModule m).types) = visit (index m) (checkWorker m.types) := by
  funext request todo seen
  unfold visit
  rw [lookup]
  cases (index m)[request.1]? <;> with_unfolding_all rfl

private theorem workers_view : checkWorkers (taskModule m) = checkWorkers m := by
  funext roots
  simp only [checkWorkers,walk_eq,visit_view]

theorem validate_view : validate (taskModule m) = validate m := by simp only [validate,roots_view,workers_view]

theorem validate_same (same : Effects.Same m out) : validate m = validate out :=
  validate_view.symm.trans ((congrArg validate (same_module same)).trans validate_view)

/-- Replaying task validation on the returned module produces the
    same result as the original pass before resident annotations. -/
theorem frontend_validated (ok : Frontend.admit graph provider opts = .ok front) : validate front.checked = .ok () := by
  by_cases ordinary : front.operations = none
  · obtain ⟨m,checked,_,same⟩ := (Effects.ordinary_frontend ok ordinary).validation
    exact (validate_same same).symm.trans checked
  · have empty := (Effects.operations_empty ok ordinary).2
    simp [validate,taskRoots,checkWorkers,empty,pure,Except.pure,Bind.bind,Except.bind]

end ViveProofs.Scheduling.Workers
