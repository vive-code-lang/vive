-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Instances
import ViveProofs.Parser.Family.Scope.Order

/-! Every tuple uses the same outer environment. Its field values
    are first resolved against that environment; then the ordered
    fields bind their own names, shadowing inherited ones. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Std (HashMap)

def fields (b : StaticBlock) (parent : ScopeMap) (row : Array String) :=
  (b.family.names.toList.zip (row.toList.map fun v => parent[v]?.getD v)).filter (·.1 != "_")

def extend (b : StaticBlock) (parent : ScopeMap) (row : Array String) :=
  parent.insertMany (fields b parent row)

theorem extend_eq (b : StaticBlock) (parent : ScopeMap) (row : Array String) :
    parent.insertMany (Vive.Surface.Frame.Substitution.columns b.family.names (row.map fun v => parent.getD v v)) =
      extend b parent row := by
  simp [extend, fields, Vive.Surface.Frame.Substitution.columns, HashMap.getD_eq_getD_getElem?]

private theorem many (env : ScopeMap) (xs : List (String × String)) :
    env.insertMany xs = xs.foldl (fun h field => h.insert field.1 field.2) env := by
  induction xs generalizing env with
  | nil => simp
  | cons x xs ih => cases x; rw [List.foldl_cons,HashMap.insertMany_cons,ih]

theorem lookup (b : StaticBlock) (parent : ScopeMap) (row : Array String) (key value : String) :
    (extend b parent row)[key]? = some value ↔ Scope.Search (fun item v => item = (key,v)) (fields b parent row)
      (parent[key]? = some ·) value := by
  rw [extend,many]
  apply Scope.fold (lookup:=fun h : ScopeMap => fun v => h[key]? = some v)
  intro s x v
  obtain ⟨k,w⟩ := x
  by_cases eq : k = key <;> simp [Scope.Prefer,Scope.Empty,HashMap.getElem?_insert,eq]

end Composed

end ViveProofs.Parser.Family
