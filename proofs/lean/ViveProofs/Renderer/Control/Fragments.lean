-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Invocation
import Vive.C.Scalar.Worker.Labels

/-! Relabelling a scalar block changes its control destination while
    preserving both definedness and the complete store. Negating a
    branch condition exchanges its two continuations. -/
namespace ViveProofs.Renderer.Control
open Vive.C.Scalar Vive.C.Scalar.Control
variable {addr : Address} {helpers : Helpers} {src dst : Worker} {layout : Layout}

private def target (r : String → String) (out : Exit) : Exit := ⟨r out.label,out.store⟩

private theorem mapped_bind (o : Option α) (k : α → Option β) (f : β → γ) :
    (o.bind k).map f = o.bind fun a => (k a).map f := by cases o <;> rfl

private theorem mapped_if (p : Prop) [Decidable p] (x y : Option α) (f : α → β) :
    (if p then x else y).map f = if p then x.map f else y.map f := by split <;> rfl

private theorem action (r) (a : Action) (k : Continuation) (s : State) :
    (retarget r a).exec addr (fun state => (k state).map (target r)) s helpers =
      (a.exec addr k s helpers).map (target r) := by
  cases a <;> simp only [retarget,Action.exec,bind,pure,mapped_bind,mapped_if,Option.map_some,target] <;> rfl

private theorem actions (r) (xs : List Action) (k : Continuation) :
    executeWith helpers addr (xs.map (retarget r)) (fun s => (k s).map (target r)) =
      fun s => (executeWith helpers addr xs k s).map (target r) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    funext s
    change (retarget r a).exec addr (executeWith helpers addr (xs.map _) _) s helpers = _
    rw [ih,action]
    rfl

private theorem orient (f : Fragment) (store : Store) : (positive f).exec addr store helpers = f.exec addr store helpers := by
  unfold positive
  split
  · rename_i ds test no yes
    simp only [Fragment.exec,executeWith,List.foldr_cons,List.foldr_nil,Action.exec,Expr.eval]
    cases test.eval ((State.enter ds store).lookup addr) helpers with
    | none => rfl
    | some x =>
      by_cases zero : x.val = 0 <;> simp [unary,truth,zero,beq_eq_false_iff_ne]
  · rfl

theorem body (layout : Layout) (f : Fragment) (store : Store) :
    (layout.body f).exec addr store helpers = (f.exec addr store helpers).map layout.exit := by
  cases layout with
  | plain =>
    change f.exec addr store helpers = _
    cases f.exec addr store helpers <;> rfl
  | mapped r =>
    unfold Layout.body fragment
    rw [orient]
    exact congrFun (actions r f.body (fun s => some ⟨f.next,s.store⟩)) _

theorem translated (eq : (Layout.mapped r).body f = (Layout.mapped id).body g) :
    g.exec addr store helpers = (f.exec addr store helpers).map (Layout.mapped r).exit := by
  have run_ := body (addr := addr) (helpers := helpers) (Layout.mapped r) f store
  rw [eq,body] at run_
  cases hit : g.exec addr store helpers <;> rw [hit] at run_ <;> exact run_

theorem variables (h : Projection layout src dst) : dst.vars = src.vars := by
  rw [Worker.vars,Worker.vars,h.params,h.locals]

theorem address (h : Projection layout src dst) : dst.address = src.address := by
  unfold Worker.address
  rw [variables h]

theorem storage (h : Projection layout src dst) : dst.storage xs = src.storage xs := by
  unfold Worker.storage
  rw [variables h]

theorem continuation (layout : Layout) (site : Invocation) (ok : Bool) :
    (layout.call site).exit ok = layout.name (site.exit ok) := by cases ok <;> rfl

theorem entering (layout : Layout) (site : Invocation) :
    (layout.call site).enter params initial addr store = site.enter params initial addr store := rfl

theorem restore (layout : Layout) (site : Invocation) :
    (layout.call site).restore addr parent child = site.restore addr parent child := rfl

end ViveProofs.Renderer.Control
