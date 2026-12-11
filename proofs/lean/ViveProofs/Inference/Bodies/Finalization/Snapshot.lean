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

private theorem map_queries (row : Inferred) (sites : SiteMap α) (slot : α → Var) (build : α → Ty → β) :
    Query (row.resolveMap sites slot build) (sites.toList.map (fun x => slot x.2))
      (fun σ => sites.fold (fun m k item => m.insert k (build item (σ (slot item)))) {}) := by
  let g (m : SiteMap β) (x : Key × α) (t : Ty) := m.insert x.1 (build x.2 t)
  have h (m x) : Query (g m x <$> known (row.location x.1) (slot x.2)) [slot x.2]
      (fun σ => g m x (σ (slot x.2))) := (Query.known ..).map _
  unfold Inferred.resolveMap
  simp only [Std.HashMap.foldM_eq_foldlM_toList,Std.HashMap.fold_eq_foldl_toList,bind_pure_comp]
  exact Query.fold h sites.toList {}

theorem expression_queries (row : Inferred) : Query row.resolveSites (exprVars row) (exprs row) := by
  unfold Inferred.resolveSites exprVars exprs
  exact map_queries (β := ExprInfo) row row.exprs Prod.fst (fun item ty => ⟨ty,none,item.2⟩)

theorem binding_queries (row : Inferred) : Query row.resolveBindings (bindingVars row) (bindings row) :=
  map_queries row row.bindings id (fun _ ty => ty)

theorem parameter_queries (sig : Signature) :
    Query (sig.params.mapM resolveParameter) (paramVars sig) (params sig) := by
  have h (x) : Query (resolveParameter x) [x.2.1] (fun σ => (x.1.text,σ x.2.1)) := by
    unfold resolveParameter
    simp only [bind_pure_comp]
    exact (Query.known ..).map _
  exact Query.array h sig.params

end ViveProofs.Inference.Bodies.Finalization
