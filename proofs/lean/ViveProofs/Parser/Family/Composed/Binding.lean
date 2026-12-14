-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Surface.Frame.Family.Instances
import ViveProofs.Parser.Family.Scope.Order

/-! Every tuple uses the same outer environment. Its field values
    come from the selected collection. Binding its ordered fields
    shadows inherited names without reinterpreting the values. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (StaticBlock RowSites)
open Vive.Surface.Frame.FamilyOutput (InstanceScope RowAuthor RowSelection)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Std (HashMap)

def fields (b : StaticBlock) (row : Array String) :=
  (b.family.names.toList.zip row.toList).filter (·.1 != "_")

def extend (b : StaticBlock) (parent : InstanceScope) (row : Array String × Nat) :=
  (parent.selection b).select row

theorem lookup (b : StaticBlock) (parent : InstanceScope) (row : Array String × Nat) (key value : String) :
    (extend b parent row).values[key]? = some value ↔ Scope.Search (fun item v => item = (key,v)) (fields b row.1)
      (parent.values[key]? = some ·) value := by
  change (parent.values.insertMany (fields b row.1))[key]? = some value ↔ _
  rw [Vive.Analysis.insertMany_foldl]
  apply Scope.fold (lookup:=fun h : ScopeMap => fun v => h[key]? = some v)
  intro s x v
  obtain ⟨k,w⟩ := x
  by_cases eq : k = key <;> simp [Scope.Prefer,Scope.Empty,HashMap.getElem?_insert,eq]

private theorem uniform (s : InstanceScope) (file : RowAuthor) (lines : Array String)
    (sites : RowSites) (names values : List String) (width : names.length = values.length) :
    s.rowKeys file lines none sites ((names.zip names).filter (·.1 != "_")) =
    s.rowKeys file lines none sites ((names.zip values).filter (·.1 != "_")) := by
  unfold InstanceScope.rowKeys
  generalize s.keys = keys
  induction names generalizing values keys with
  | nil => rfl
  | cons name ns ih =>
    cases values with
    | nil => simp at width
    | cons v vs =>
      have hw : ns.length = vs.length := by simpa using width
      have eq : s.input? file lines none name = s.input? file lines none v := rfl
      by_cases h : name = "_"
      · subst name
        simpa using ih vs hw keys
      · simp only [List.zip_cons_cons,List.filter_cons,bne_iff_ne,if_pos h,List.foldl_cons,eq]
        apply ih vs hw

/-- For each complete catalog row, prebinding the sites produces exactly
    the keys from visiting that row, including shadowing and skipped fields. -/
theorem catalog_keys (p : InstanceScope) (b : StaticBlock) (row : Array String × Nat)
    (source : p.source? = some (file,lines)) (shared : b.family.sites = .common sites)
    (width : b.family.names.size = row.1.size) :
    (extend b p row).keys = p.rowKeys file lines none sites (fields b row.1) := by
  simp only [extend,InstanceScope.selection,InstanceScope.plan,RowSelection.select,source,shared]
  apply uniform
  simpa using width

/-- A list keeps the source and lexical slice of each individual cell. -/
theorem cell_keys (p : InstanceScope) (b : StaticBlock) (row : Array String × Nat)
    (source : p.source? = some (file,lines)) (cells : b.family.sites = .cells sites) :
    (extend b p row).keys =
      p.rowKeys file lines b.family.argument? (sites[row.2]?.getD {}) (fields b row.1) := by
  simp only [extend,InstanceScope.selection,InstanceScope.plan,RowSelection.select,source,cells]
  rfl

/-- A protected argument without a module cannot fall through to an
    outer bare name, even after binding other fields of the row. -/
theorem protected_key (scope : InstanceScope) (owner : RowAuthor) (sites : RowSites)
    (hole : key.front = '{') (fresh : ∀ p ∈ rest, p.1 ≠ key)
    (caller : sites[key]?.bind (fun cell => scope.input? owner lines arg? value cell.toSite) = none) :
    (scope.rowKeys owner lines arg? sites (prior ++ (key,value)::rest)).find? key = some {} := by
  have hit : (scope.rowKeys owner lines arg? sites (prior ++ (key,value)::rest))[key]? = some {} := by
    unfold InstanceScope.rowKeys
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
