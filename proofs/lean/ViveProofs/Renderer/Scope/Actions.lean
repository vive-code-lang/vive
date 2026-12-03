-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Scope.Cells

/-! Executing ordinary statements in the visible frame agrees with
    projecting their complete execution in the larger frame. -/
namespace ViveProofs.Renderer.Scoped
open Vive.C.Scalar Vive.C.Scalar.Scoped

namespace Projection
variable {v : Projection} {s : State} {x y : Expr}

private def Represents (v : Projection) (outer inner : Continuation) :=
  ∀ state, outer (localState v state) = (inner state).map (transferred v)

private theorem put_local (s : State) (vars : Store) :
    {localState v s with locals := vars} = localState v {s with locals := vars} := rfl

private theorem named (s : State) : (localState v s).locals = s.locals := rfl
private theorem entered (s : Store) : State.enter decls (v.cut s) = localState v (State.enter decls s) := rfl

private theorem map_if (p : Prop) [Decidable p] (x y : Option α) (f : α → β) :
    (if p then x else y).map f = if p then x.map f else y.map f := by split <;> rfl

private theorem action (a : Action) (owned : ∀ o ∈ involved a, v.allows o) (same : Represents v k k') :
    Represents v (fun s => a.exec v.outer k s ops) (fun s => a.exec v.inner k' s ops) := by
  intro s
  unfold Represents at same
  cases a with
  | initializeConst i e =>
    have yes : v.Binds e := owned
    simp only [Action.exec,expression yes,named,bind,Option.map_bind,put_local,same,Function.comp_def]
  | assign p e =>
    obtain ⟨valid,h⟩ := List.forall_mem_cons.mp owned
    have ready : v.Binds e := h
    simp only [Action.exec,expression ready,write valid,bind,Option.bind_map,Option.map_bind,Function.comp_def,same]
  | branch test label =>
    have ready : v.Binds test := owned
    simp only [Action.exec,expression ready,bind,Option.map_bind,Function.comp_def,map_if,same]
    rfl
  | overflow _ x y p _ =>
    obtain ⟨valid,h⟩ := List.forall_mem_cons.mp owned
    have both : v.Binds x ∧ v.Binds y := List.forall_mem_append.mp h
    simp only [Action.exec,expression both.1,expression both.2,write valid,bind,Option.bind_map,Option.map_bind,
      Function.comp_def,object valid,map_if,same]
    rfl

private theorem acts (xs : List Action) (owned : ∀ a ∈ xs, ∀ o ∈ involved a, v.allows o)
    (same : Represents v k k') : Represents v (executeWith ops v.outer xs k) (executeWith ops v.inner xs k') := by
  induction xs with
  | nil => exact same
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp owned
    exact action a first (ih rest)

theorem flow {f : Fragment} (ok : ∀ a ∈ f.body, ∀ o ∈ involved a, v.allows o) :
    f.exec v.outer (v.cut store) ops = (f.exec v.inner store ops).map (transferred v) := by
  unfold Fragment.exec
  rw [entered]
  exact acts f.body ok (fun _ => rfl) _

end Projection

theorem flow {v : View} {f : Fragment} (ok : v.Contains (.transfer f)) :
    f.exec v.outer (v.cut store) ops = (f.exec v.inner store ops).map (transferred v) :=
  (projection v).flow ok

end ViveProofs.Renderer.Scoped
