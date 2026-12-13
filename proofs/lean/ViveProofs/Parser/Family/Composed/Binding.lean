-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Surface.Frame.Family.Instances
import ViveProofs.Parser.Family.Scope.Order

/-! Every tuple uses the same outer environment. Its field values
    come from the selected collection. Binding its ordered fields
    shadows inherited names without reinterpreting the values. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer InstanceScope)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Std (HashMap)

def fields (b : StaticBlock) (row : Array String) :=
  (b.family.names.toList.zip row.toList).filter (·.1 != "_")

def extend (b : StaticBlock) (parent : InstanceScope) (row : Array String × Nat) :=
  parent.select b row

theorem lookup (b : StaticBlock) (parent : InstanceScope) (row : Array String × Nat) (key value : String) :
    (extend b parent row).values[key]? = some value ↔ Scope.Search (fun item v => item = (key,v)) (fields b row.1)
      (parent.values[key]? = some ·) value := by
  change (parent.values.insertMany (fields b row.1))[key]? = some value ↔ _
  rw [Vive.Analysis.insertMany_foldl]
  apply Scope.fold (lookup:=fun h : ScopeMap => fun v => h[key]? = some v)
  intro s x v
  obtain ⟨k,w⟩ := x
  by_cases eq : k = key <;> simp [Scope.Prefer,Scope.Empty,HashMap.getElem?_insert,eq]

end Composed

end ViveProofs.Parser.Family
