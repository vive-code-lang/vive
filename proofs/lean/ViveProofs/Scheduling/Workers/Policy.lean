-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Roots
import ViveProofs.Scheduling.Workers.Closure

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency Vive.Surface.Concurrency.WorkerGraph

abbrev Parameter := ParamDecl × (String × Ty)

def formals (fn : CheckedFunction) := ((functionDecl fn).params.zip fn.params).toList

def IsView (t : Ty) := t = .view .bytes ∨ t = .view .words

theorem readonly_iff (t : Ty) : readonly t ↔ IsView t := by
  cases t <;> simp [readonly,IsView]
  rename_i kind
  cases kind <;> simp

def editRoot (edit : Bool) (p : Parameter) :=
  edit && p.1.mode == .edit && p.2.2 == .view .mutableBytes

def Permitted (env : TypeEnv) (edit : Bool) (p : Parameter) :=
  editRoot edit p ∨ (p.1.mode = .value ∧ copyable env p.2.2) ∨
    (edit = false ∧ p.1.mode = .view ∧ IsView p.2.2)

private theorem condition {p : Prop} [Decidable p] {yes no : Except String α} :
    (if p then yes else no) = .ok x ↔ (p ∧ yes = .ok x) ∨ (¬p ∧ no = .ok x) := by
  split <;> simp_all

private theorem mode (p q : ParamMode) : (p == q) = true ↔ p = q := by
  cases p <;> cases q <;> first | exact ⟨fun _ => rfl,fun _ => rfl⟩ | constructor <;> intro h <;> cases h

theorem permitted_readonly (env) (p : Parameter) :
    Permitted env false p ↔ (p.1.mode = .value ∧ copyable env p.2.2) ∨ (p.1.mode = .view ∧ IsView p.2.2) := by
  simp [Permitted,editRoot]

theorem permitted_editable (env) (p : Parameter) :
    Permitted env true p ↔ (p.1.mode = .edit ∧ p.2.2 = .view .mutableBytes) ∨
      (p.1.mode = .value ∧ copyable env p.2.2) := by
  simp [Permitted,editRoot,mode]

private theorem parameter_iff (env path edit count pair) :
    workerParameter env path edit count pair = .ok n ↔
      Permitted env edit pair ∧ n = (if editRoot edit pair then count+1 else count) := by
  obtain ⟨p,name,t⟩ := pair
  unfold workerParameter
  simp only [Permitted,editRoot,←readonly_iff]
  have choose (a b : Bool) (n m : Nat) :
      (a ∧ m+1 = n ∨ ¬a ∧ b ∧ m = n) ↔ (a ∨ b) ∧ n = (if a then m+1 else m) := by
    cases a <;> cases b <;> simp [eq_comm]
  have h := choose (edit && p.mode == .edit && t == .view .mutableBytes)
    ((p.mode == .value && copyable env t) || (!edit && p.mode == .view && readonly t)) n count
  simpa [condition,mode,Bind.bind,Except.bind,pure,Except.pure,failAt,and_assoc] using h

private theorem binds {a : Except String α} {f : α → Except String β} :
    (a >>= f) = .ok x ↔ ∃ y, a = .ok y ∧ f y = .ok x := by
  cases a <;> simp [Bind.bind,Except.bind]

theorem formals_iff (xs : List Parameter) (base : Nat) :
    xs.foldlM (workerParameter env path edit) base = .ok n ↔
      (∀ p ∈ xs, Permitted env edit p) ∧ n = base + xs.countP (editRoot edit) := by
  induction xs generalizing base with
  | nil => simp [pure,Except.pure,eq_comm]
  | cons p ps ih =>
    rw [List.foldlM_cons,binds]
    simp only [parameter_iff,ih]
    cases e : editRoot edit p <;> simp [e,List.countP_cons,and_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- A reached worker has a closed statement body, a copyable value,
    permitted formal arguments and at most one incoming edit root. -/
def ValidWorker (types : TypeEnv) (fn : CheckedFunction) (edit : Bool) :=
  ∃ body, checkedStatements fn = some body ∧ fn.effects = #[] ∧ copyable types fn.result ∧
    (∀ p ∈ formals fn, Permitted types edit p) ∧ (formals fn).countP (editRoot edit) ≤ 1 ∧
    pureBlock types fn body (if edit then .editable else .readonly) = .ok ()

theorem worker_iff (types : TypeEnv) : Implements (checkWorker types) (ValidWorker types) := by
  intro request fn
  unfold checkWorker ValidWorker
  simp only [← Array.foldlM_toList]
  cases b : checkedStatements fn with
  | none => simp [b,missing,failAt]
  | some body =>
    simp [b,condition,binds,and_assoc,exists_and_left,← Array.foldlM_toList,formals_iff,formals,failAt,pure,Except.pure]

private theorem accepts_unit (r : Except String α) : discard r = .ok () ↔ ∃ v, r = .ok v := by
  cases r <;> simp [discard,Functor.mapConst,Functor.map,Except.map,Function.comp_def,Bind.bind,Except.bind,pure,Except.pure]

theorem check_workers_iff (m : CheckedModule) (roots : Array TaskCall) :
    checkWorkers m roots = .ok () ↔ Closed (index m) (ValidWorker m.types) roots := by
  rw [← accepts (worker_iff m.types)]
  unfold checkWorkers
  by_cases empty : roots.isEmpty
  · have e : roots = #[] := by simpa using empty
    subst roots
    rw [walk]
    simp [pure,Except.pure]
  · simp only [if_neg empty,pure_bind]
    exact accepts_unit _

theorem validate_closed (m : CheckedModule) :
    validate m = .ok () ↔ ∃ roots, taskRoots m = .ok roots ∧ Closed (index m) (ValidWorker m.types) roots := by
  simp only [validate_iff,check_workers_iff]

end ViveProofs.Scheduling.Workers
