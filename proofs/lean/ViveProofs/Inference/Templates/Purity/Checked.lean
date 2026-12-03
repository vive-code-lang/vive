-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Purity.Traversal
import Vive.Surface.Elaboration.Templates

/-! Every checked procedure reachable from a concrete worker has a
    statement body, an empty effect row, and admissible value types
    at its input, return and expression positions. The declaration
    table must contain every reachable procedure. -/

namespace ViveProofs.Inference.Templates.Purity

open Vive.Surface Vive.Surface.Elaboration

open CallClosure (Index)
open Elaboration.Templates (checkedStep enqueueChecked checkedIndex inspectChecked checkPure scalarOrResult)

abbrev Policy := Option (Ty → Bool)

/-- The numeric policy admits scalar parameters and scalar or
    scalar-payload Result values. Other callers may provide their own
    policy, requiring value modes on the authored parameters. -/
def Admissible (env : TypeEnv) (values params : Policy) (f : CheckedFunction) :=
  ∃ fn body, f.decl.value = .function fn ∧ fn.body = .statements body ∧
    f.effects = #[] ∧ (∀ ann, fn.effects = some ann → ann = #[]) ∧
    (params.isSome → ∀ p ∈ fn.params, p.mode = .value) ∧
    values.getD (scalarOrResult env) f.result ∧
    (∀ p ∈ f.params, params.getD env.isScalar p.2) ∧
    ∀ (k : Nat × Nat) info, f.exprs[k]? = some info → values.getD (scalarOrResult env) info.type

private theorem every (m : SiteMap ExprInfo) (p : Ty → Bool) :
    m.fold (fun ok _ info => ok && p info.type) true = true ↔
      ∀ (k : Nat × Nat) info, m[k]? = some info → p info.type := by
  let op := fun (ok : Bool) (pair : (Nat × Nat) × ExprInfo) => ok && p pair.2.type
  have each (xs : List ((Nat × Nat) × ExprInfo)) (init : Bool) :
      xs.foldl op init = true ↔ init ∧ ∀ row ∈ xs, p row.2.type := by
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons,ih,List.forall_mem_cons,op,Bool.and_eq_true,and_assoc]
  rw [Std.HashMap.fold_eq_foldl_toList]
  change m.toList.foldl op true = true ↔ _
  rw [each]
  simp only [true_and,Prod.forall,Std.HashMap.mem_toList_iff_getElem?_eq_some]

private theorem all_mem (xs : Array α) (p : α → Bool) : xs.all p = true ↔ ∀ x ∈ xs, p x := by
  simp only [← Array.all_toList,List.all_eq_true,Array.mem_toList]

private theorem mode (m : ParamMode) : (m == .value) = true ↔ m = .value := by cases m <;> constructor <;> intro h <;> first | rfl | cases h

theorem inspect_iff (env : TypeEnv) (context : String) (values params : Policy) (f : CheckedFunction) :
    inspectChecked env context values params f = .ok () ↔ Admissible env values params f := by
  unfold inspectChecked Admissible
  cases f.decl.value <;> try {simp [failAt]}
  rename_i fn
  cases fn with
  | mk types args result effects exits body span =>
    cases body <;> try {simp [failAt]}
    simp only [Bool.and_true,Bool.and_eq_true,Bool.or_eq_true,every,all_mem,beq_iff_eq,Array.isEmpty_iff]
    cases effects <;> cases params <;> simp [pure,Except.pure,failAt,and_assoc,all_mem,every,mode,-Array.all_eq_true]

private theorem extend (index : Index CheckedFunction) (msg : String) (f : CheckedFunction) (cs : Array String) (todo : List String) :
    Decides (cs.foldlM (enqueueChecked index msg f) todo) (∀ name ∈ cs, name ∈ index)
      (fun ys => ∀ k, k ∈ ys ↔ k ∈ todo ∨ k ∈ cs) := by
  have each (xs : List String) (todo : List String) :
      Decides (xs.foldlM (enqueueChecked index msg f) todo) (∀ name ∈ xs, name ∈ index)
        (fun ys => ∀ k, k ∈ ys ↔ k ∈ todo ∨ k ∈ xs) := by
    induction xs generalizing todo with
    | nil => simp [Decides,pure,Except.pure]
    | cons name xs ih =>
      by_cases inside : name ∈ index
      · have h := ih (name::todo)
        simp only [List.foldlM_cons,enqueueChecked,← Std.HashMap.mem_iff_contains,inside,↓reduceIte]
        simp only [List.forall_mem_cons,inside,true_and]
        simpa [pure,Except.pure,Bind.bind,Except.bind,or_assoc,or_comm,or_left_comm] using h
      · simp [Decides,failAt,enqueueChecked,← Std.HashMap.mem_iff_contains,inside,Bind.bind,Except.bind]
  simpa using each cs.toList todo

def checked (env : TypeEnv) (functions : Array CheckedFunction) (values params : Policy) : Graph CheckedFunction :=
  { index := checkedIndex functions
    valid := fun f => Admissible env values params f ∧ ∀ n ∈ f.calls, n ∈ checkedIndex functions
    calls := fun f n => n ∈ f.calls
    supplies := fun _ _ => False }

private theorem checked_step (env : TypeEnv) (fs : Array CheckedFunction) (values params : Policy) (msg : String) :
    Accepts (checked env fs values params) (checkedStep env (checkedIndex fs) msg values params) := by
  intro f todo roots
  unfold checkedStep
  cases h : inspectChecked env msg values params f with
  | error e =>
    intro good
    have ok := (inspect_iff env msg values params f).mpr good.1
    rw [h] at ok; cases ok
  | ok _ =>
    have good := (inspect_iff ..).mp h
    have ext := extend (checkedIndex fs) msg f f.calls todo
    change Decides (f.calls.foldlM (enqueueChecked (checkedIndex fs) msg f) todo >>= fun next => .ok (next,roots)) _ _
    cases val : f.calls.foldlM (enqueueChecked (checkedIndex fs) msg f) todo <;> rw [val] at ext
    · exact fun h => ext h.2
    · exact ⟨⟨good,ext.1⟩, ext.2,fun k => by simp [checked]⟩

/-- A path in the checked call graph must end in a source procedure
    satisfying the requested policy. This also rules out provider edges. -/
def Pure (env : TypeEnv) (fs : Array CheckedFunction) (roots : String → Prop)
    (values params : Policy := none) :=
  ∀ n, Reach (checked env fs values params) roots n →
    ∃ f, (checkedIndex fs)[n]? = some f ∧ Admissible env values params f

theorem legal_iff (env : TypeEnv) (fs : Array CheckedFunction) (base : String → Prop) (values params : Policy) :
    Legal (checked env fs values params) (Reach (checked env fs values params) base) ↔
      Pure env fs base values params := by
  constructor
  · intro legal n path
    obtain ⟨f,hit,good,_⟩ := legal n path
    exact ⟨f,hit,good⟩
  · intro pure_ n path
    obtain ⟨f,hit,good⟩ := pure_ n path
    refine ⟨f,hit,good,?_⟩
    intro k edge
    obtain ⟨x,mem,_⟩ := pure_ k (.follow path hit edge (by simp))
    have has : (checkedIndex fs)[k]?.isSome := by simp [mem]
    simpa using has

theorem checked_iff (env : TypeEnv) (fs : Array CheckedFunction) (roots : CallClosure.Names)
    (msg : String) (values params : Policy) :
    checkPure env fs roots msg values params = .ok () ↔ Pure env fs (· ∈ roots) values params := by
  let g := checked env fs values params
  let step := checkedStep env (checkedIndex fs) msg values params
  have read := (decides g step (checked_step env fs values params msg) roots.toList (· ∈ roots) (fun _ => Std.HashSet.mem_toList)).accepts
  rw [legal_iff] at read
  rw [← read]
  change discard (CallClosure.walk g.index step {} roots.toList {}) = .ok () ↔ _
  cases CallClosure.walk g.index step {} roots.toList {} <;> simp [discard,Functor.mapConst,Functor.map,Except.map]

end ViveProofs.Inference.Templates.Purity
