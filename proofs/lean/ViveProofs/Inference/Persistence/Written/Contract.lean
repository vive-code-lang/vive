-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Authored
import ViveProofs.Inference.Bodies.Setup.Explicit

/-! The nominal types written in a resolved declaration persist
    in its emitted contract, irrespective of the syntax of its
    body and the other procedures in the module. -/
namespace ViveProofs.Inference.Persistence.Written
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (sourceResult)

def parameter (env : TypeEnv) (x : ParamDecl) := x.type.map fun ref => (x.name.text,paramType env ref x.mode)

def resolve (env : TypeEnv) (fn : FunctionDecl) : Option Headers.Ground := do
  let ps ← fn.params.toList.mapM (parameter env)
  let t ← fn.result
  return ⟨ps,env.resolve t⟩

def Explicit (fn : FunctionDecl) := (∀ p ∈ fn.params, p.type.isSome) ∧ fn.result.isSome

structure Matches (env : TypeEnv) (w : Work) (g : Headers.Ground) : Prop where
  labels : g.params.map Prod.fst = declaredNames w
  slots : ∀ (i : Nat) ty, (Headers.annotations (Headers.source env w))[i]? = some (some ty) →
    (g.params.map Prod.snd ++ [g.result])[i]? = some ty

theorem Matches.count (h : Matches env w g) : g.params.length = w.function.params.size := by
  simpa [declaredNames] using congrArg List.length h.labels

theorem Matches.labeled (h : Matches env w g) (i) (b : i < w.function.params.size)
    (ty : g.params[i]?.map Prod.snd = some t) : g.params[i]? = some (w.function.params[i].name.text, t) := by
  have l : i < g.params.length := h.count.symm ▸ b
  have name := congrArg (fun ns : List String => ns[i]?) h.labels
  simp [declaredNames, b, l] at name
  simp [l] at ty
  rw [List.getElem?_eq_getElem l]
  exact congrArg some (Prod.ext name ty)

theorem Matches.input (h : Matches env w g) (i) (b : i < w.function.params.size)
    (wrote : w.function.params[i].type = some ref) :
    g.params[i]? = some (w.function.params[i].name.text,paramType env ref w.function.params[i].mode) := by
  have l : i < g.params.length := h.count.symm ▸ b
  have ty := h.slots i (paramType env ref w.function.params[i].mode) (by
    simp [Headers.annotations, Headers.source, Headers.sourceParameter, List.getElem?_append, b, wrote])
  exact h.labeled i b (by simpa [List.getElem?_append, l] using ty)

theorem Matches.result (h : Matches env w g) (r : sourceResult env w = some t) : g.result = t := by
  have hit := h.slots w.function.params.size t (by simp [Headers.annotations,Headers.source,r])
  simpa [←h.count] using hit

private theorem present {xs : List α} {ys : List β} (op : α → Option β) (same : xs.map op = ys.map some) :
    xs.mapM op = some ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys => obtain ⟨v,tail⟩ := List.cons.inj same; simp [List.mapM_cons,v,ih tail]

theorem Matches.params (h : Matches env w g) (known : ∀ p ∈ w.function.params, p.type.isSome) :
    w.function.params.toList.mapM (parameter env) = some g.params := by
  apply present
  apply List.ext_getElem
  · simpa using h.count.symm
  intro i hi hj
  have b : i < w.function.params.size := by simpa using hi
  have l : i < g.params.length := by simpa using hj
  obtain ⟨ref,hit⟩ := Option.isSome_iff_exists.mp (known _ (Array.getElem_mem b))
  simpa [l,parameter,hit] using (h.input i b hit).symm

theorem Matches.exact (h : Matches env w g) (all : Explicit w.function) : resolve env w.function = some g := by
  obtain ⟨r,wrote⟩ := Option.isSome_iff_exists.mp all.2
  have ret := h.result (t := env.resolve r) (by simp [Headers.sourceResult,wrote])
  simp [resolve,h.params all.1,wrote,←ret]

theorem checkPrepared_slot (ok : checkPrepared units env ext pub = .ok out) (row : f ∈ out.functions)
    (orig : Original f.decl.name.text) (ann : Headers.slot (Headers.planned (workList units) env) (f.decl.name.text,i) = some (some t)) :
    (positions f)[i]? = some t := by
  obtain ⟨_,_,_,_,_,prep,read,later,rows,_⟩ := prepared_rows ok
  have start := Bodies.Setup.annotated prep (Bodies.Setup.installation (Headers.prepared prep).catalog read) ann
  exact (rows _ (Array.mem_toList.mpr row)).atPosition i (later.position orig start)

theorem checkPrepared_row (ok : checkPrepared units env ext pub = .ok out)
    (unique : Headers.UniqueNames (workList units)) (mem : w ∈ workList units) (orig : Original w.decl.name.text)
    (row : f ∈ out.functions) (name : f.decl.name.text = w.decl.name.text) : Matches env w (contract f) := by
  refine ⟨checkPrepared_names ok unique mem orig row name,?_⟩
  intro i ty ann
  refine checkPrepared_slot ok row (name.symm ▸ orig) ?_
  simpa [Headers.slot,name,Headers.planned,Headers.authored_name unique mem] using ann

end ViveProofs.Inference.Persistence.Written
