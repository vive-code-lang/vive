-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Surface.Frame.Family.Instances
import ViveProofs.Parser.Family.Scope.Order

/-! Every tuple uses the same outer environment. Its field values
    come from the selected collection. Binding its ordered fields
    shadows inherited names without reinterpreting the values. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (StaticBlock RowSites CellSite LocalKey)
open Vive.Surface.Frame.FamilyOutput (InstanceScope RowAuthor RowSelection)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Std (HashMap)

def fields (b : StaticBlock) (row : Array String) :=
  (b.family.names.toList.zip row.toList).filter (·.1 != "_")

def rowKeys (s : InstanceScope) (file : RowAuthor) (lines : Array String)
    (arg? : Option String) (sites : String → Option CellSite) (terms : List (String × String)) :=
  terms.foldl (fun keys (k,v) =>
    Vive.Surface.Frame.FamilyOutput.bindKey keys k ((sites k).bind (fun cell => s.input? file lines arg? v cell.toSite))) s.keys

open Vive.Surface.Frame.Substitution in
private theorem cellRow (p : InstanceScope) (f : Vive.Surface.Frame.Family) (values : Array String) (i : Nat) :
    p.cellRow f file lines line values i =
      (p.values.insertMany (columns f.names values),
       rowKeys p file lines f.argument? (f.origins i).get? (columns f.names values)) := by
  rw [InstanceScope.cellRow,foldColumns_eq,Vive.Analysis.insertMany_foldl,rowKeys]
  generalize columns f.names values = terms
  generalize p.values = env, p.keys = keys
  induction terms generalizing env keys with
  | nil => rfl
  | cons cell rest ih =>
    cases cell
    simp only [List.foldl_cons]
    exact ih _ _

open Vive.Surface.Frame.Substitution in
theorem row_values (p : InstanceScope) (f : Vive.Surface.Frame.Family) (values : Array String) (i : Nat) :
    ((p.plan f rows).select values i).values = p.values.insertMany (columns f.names values) := by
  cases owner : p.source? <;> cases sites : f.sites <;>
    simp only [InstanceScope.plan,owner,sites,cellRow,addColumns]

def extend (b : StaticBlock) (parent : InstanceScope) (row : Array String × Nat) :=
  (parent.selection b).select row.1 row.2

theorem lookup (b : StaticBlock) (parent : InstanceScope) (row : Array String × Nat) (key value : String) :
    (extend b parent row).values[key]? = some value ↔ Scope.Search (fun item v => item = (key,v)) (fields b row.1)
      (parent.values[key]? = some ·) value := by
  rw [extend, InstanceScope.selection, row_values]
  change (parent.values.insertMany (fields b row.1))[key]? = some value ↔ _
  rw [Vive.Analysis.insertMany_foldl]
  apply Scope.fold (lookup:=fun h : ScopeMap => fun v => h[key]? = some v)
  intro s x v
  obtain ⟨k,w⟩ := x
  by_cases eq : k = key <;> simp [Scope.Prefer,Scope.Empty,HashMap.getElem?_insert,eq]

/-- For each complete catalog row, prebinding the sites produces exactly
    the keys from visiting that row, including shadowing and skipped fields. -/
theorem catalog_keys (p : InstanceScope) (b : StaticBlock) (row : Array String × Nat)
    (source : p.source? = some (file,lines)) (shared : b.family.sites = .common sites index)
    (width : b.family.names.size = row.1.size) :
    (extend b p row).keys = rowKeys p file lines none (b.family.origins row.2).get? (fields b row.1) := by
  have complete : b.family.names.toList.length ≤ row.1.toList.length := by simpa using Nat.le_of_eq width
  simp only [extend,InstanceScope.selection,InstanceScope.plan,RowSelection.select,source,shared,
    InstanceScope.catalogKeys,rowKeys,fields,←Array.foldl_toList]
  conv =>
    lhs
    rw [←List.map_fst_zip complete,List.foldl_map]
  rw [List.foldl_filter]
  simp only [beq_iff_eq,bne_iff_ne,ite_not]
  simp only [←List.foldl_attach (l:=b.family.names.toList.zip row.1.toList)]
  congr 1
  funext acc x
  obtain ⟨⟨k,v⟩,mem⟩ := x
  have hit := Array.mem_toList_iff.mp (List.of_mem_zip mem).1
  have used (field : k ≠ "_") (slot : index ≠ some k) :
      b.family.names.any (fun n => n != "_" && index != some n) := by
    exact Array.any_eq_true'.mpr ⟨k,hit,by simp [field,slot]⟩
  cases sites <;> by_cases skip : k = "_" <;> by_cases pos : index = some k <;>
    simp [Vive.Surface.Frame.Family.origins,RowSites.get?,shared,hit,InstanceScope.input?,skip,pos,used]

/-- A list keeps the source and lexical slice of each individual cell. -/
theorem cell_keys (p : InstanceScope) (b : StaticBlock) (row : Array String × Nat)
    {covered : Vive.Surface.Frame.FamilySites.Covers b.family.names columns}
    (source : p.source? = some (file,lines)) (cells : b.family.sites = .cells columns sites covered) :
    (extend b p row).keys =
      rowKeys p file lines b.family.argument? (b.family.origins row.2).get? (fields b row.1) := by
  simp only [extend,InstanceScope.selection,InstanceScope.plan,RowSelection.select,source,cells,
    cellRow]
  rfl

/-- A protected argument without a module cannot fall through to an
    outer bare name, even after binding other fields of the row. -/
theorem protected_key (scope : InstanceScope) (owner : RowAuthor) (sites : String → Option CellSite)
    (hole : key.front = '{') (fresh : ∀ p ∈ rest, p.1 ≠ key)
    (caller : (sites key).bind (fun cell => scope.input? owner lines arg? value cell.toSite) = none) :
    (rowKeys scope owner lines arg? sites (prior ++ (key,value)::rest)).find? key = some {} := by
  have hit : (rowKeys scope owner lines arg? sites (prior ++ (key,value)::rest))[key]? = some {} := by
    unfold rowKeys Vive.Surface.Frame.FamilyOutput.bindKey
    rw [List.foldl_append,List.foldl_cons]
    apply List.foldlRecOn (motive := fun (keys : Vive.Surface.Frame.LocalKeys) => keys[key]? = some {})
    · simp [hole,caller]
    · rintro keys kept ⟨label,v⟩ mem
      have different : label ≠ key := fresh _ mem
      dsimp only
      split <;> try split
      all_goals simp [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,different,kept]
  simp [Vive.Surface.Frame.LocalKeys.find?,hit]

end Composed

end ViveProofs.Parser.Family
