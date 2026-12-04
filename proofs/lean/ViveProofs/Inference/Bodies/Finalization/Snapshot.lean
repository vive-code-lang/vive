-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Fold

/-! The expression, binding and parameter maps of a
    candidate final row are obtained by reading its cells
    in a single model. Queries require all these reads to
    agree in every other model. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

abbrev Key := Nat × Nat
abbrev Slot := Var × Option CallTarget

def exprVars (row : Inferred) := row.exprs.toList.map fun a => a.2.1
def bindingVars (row : Inferred) := row.bindings.toList.map Prod.snd
def paramVars (sig : Signature) := sig.params.toList.map fun p => p.2.1

def exprs (row : Inferred) (σ : Assignment) : SiteMap ExprInfo :=
  row.exprs.fold (fun m k slot => m.insert k ⟨σ slot.1,none,slot.2⟩) {}

def bindings (row : Inferred) (σ : Assignment) : SiteMap Ty :=
  row.bindings.fold (fun m k v => m.insert k (σ v)) {}

def params (sig : Signature) (σ : Assignment) := sig.params.map fun p => (p.1.text,σ p.2.1)

def location (row : Inferred) (k : Key) := row.synthetic.getD k (Site.atPosition k.1 k.2)

def resolveBindings (row : Inferred) : Solve (SiteMap Ty) := do
  let mut values := {}
  for (k,v) in row.bindings do
    let t ← known (location row k) v
    values := values.insert k t
  return values

def resolveParams (sig : Signature) : Solve (Array (String × Ty)) :=
  sig.params.mapM fun (t,v,_) => do
    let ty ← known t.toSite v "unresolved private parameter contract; add an annotation"
    return (t.text,ty)

theorem expression_queries (row : Inferred) : Query row.resolveSites (exprVars row) (exprs row) := by
  let g (m : SiteMap ExprInfo) (x : Key × Slot) (t : Ty) := m.insert x.1 ⟨t,none,x.2.2⟩
  have h (m x) : Query (g m x <$> known (location row x.1) x.2.1) [x.2.1] (fun σ => g m x (σ x.2.1)) :=
    (Query.known ..).map _
  unfold Inferred.resolveSites exprs
  simp only [Std.HashMap.foldM_eq_foldlM_toList,Std.HashMap.fold_eq_foldl_toList,bind_pure_comp]
  exact Query.fold h row.exprs.toList {}

theorem binding_queries (row : Inferred) : Query (resolveBindings row) (bindingVars row) (bindings row) := by
  let g (m : SiteMap Ty) (x : Key × Var) (t : Ty) := m.insert x.1 t
  let a (x : Key × Var) (_ : SiteMap Ty) := known (location row x.1) x.2
  have h (m x) : Query (g m x <$> a x m) [x.2] (fun σ => g m x (σ x.2)) :=
    (Query.known ..).map _
  unfold resolveBindings bindings
  simp only [Std.HashMap.forIn_eq_forIn_toList,Std.HashMap.fold_eq_foldl_toList,bind_pure_comp]
  have eq := List.forIn_yield_eq_foldlM (l := row.bindings.toList) a (fun x m => g m x) {}
  change Query (id <$> (forIn row.bindings.toList {} fun x m => (fun t => ForInStep.yield (g m x t)) <$> a x m)) _ _
  rw [eq,id_map]
  exact Query.fold h row.bindings.toList {}

theorem parameter_queries (sig : Signature) : Query (resolveParams sig) (paramVars sig) (params sig) := by
  let msg := "unresolved private parameter contract; add an annotation"
  let g (x : Token × Var × ParamMode) (t : Ty) := (x.1.text,t)
  have h (x) : Query (g x <$> known x.1.toSite x.2.1 msg) [x.2.1] (fun σ => g x (σ x.2.1)) :=
    (Query.known ..).map _
  unfold resolveParams
  simp only [bind_pure_comp]
  exact Query.array h sig.params

end ViveProofs.Inference.Bodies.Finalization
