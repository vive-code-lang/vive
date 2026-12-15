-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Projection

/-! Field selectors can read one alias from a prepared scope. Repeated
    iterations may reuse any layout without changing the lexical bindings. -/
namespace ViveProofs.Parser.Family.Pass
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeProjection (Prefix aliasLayout savedLayout)
open Std (HashMap)

/-- For distinct host or product fields, the name index agrees with declaration order. -/
theorem field_lookup (rows : List (String × String)) (n : String) (distinct : (rows.map Prod.fst).Nodup) :
    (ProductFields.ofList rows).byName.get[n]? = (ProductFields.ofList rows).ordered.lookup n := by
  change (HashMap.ofList rows)[n]? = rows.lookup n
  cases found : rows.lookup n with
  | none =>
    apply HashMap.getElem?_ofList_of_contains_eq_false
    simp only [List.lookup_eq_none_iff,bne_iff_ne] at found
    simp
    exact fun ty h => found (n,ty) h rfl
  | some ty =>
    apply HashMap.getElem?_ofList_of_mem (beq_self_eq_true n)
    · simpa [List.Nodup,List.pairwise_map] using distinct
    · obtain ⟨before,after,rfl,_⟩ := List.lookup_eq_some_iff.mp found
      simp

private theorem declared_insert (a : RecordShapes) (n name key : String) (shape : RecordShape)
    (canonical : Vive.Core.TypeExpr.nominalKey name = key) :
    (a.insert n shape).declared? name = if n = key then some shape else a.declared? name := by
  by_cases eq : n = key <;>
    simp [RecordShapes.declared?,RecordShapes.insert,HashMap.getElem?_insert,canonical,eq]

private theorem fold_declared (table : HashMap String α) (layout : String → α → Option RecordShape)
    (s : RecordShapes) (name key : String) (canonical : Vive.Core.TypeExpr.nominalKey name = key) :
    (table.fold (fun out n d => (layout n d).elim out (out.insert n)) s).declared? name =
      ((table[key]?).bind (layout key) <|> s.declared? name) := by
  let add := fun (out : RecordShapes) (x : String × α) => (layout x.1 x.2).elim out (out.insert x.1)
  let selected := (table[key]?).bind (layout key)
  let found := fun (x : String × α) => x.1 == key
  have walk (xs : List (String × α)) (out : RecordShapes) (subset : ∀ x ∈ xs, x ∈ table.toList) :
      (xs.foldl add out).declared? name =
        ((if xs.any found then selected else none) <|> out.declared? name) := by
    induction xs generalizing out with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨n,d⟩ := x
      rw [List.foldl_cons,ih _ (fun y h => subset y (.tail _ h)),List.any_cons]
      have member := HashMap.mem_toList_iff_getElem?_eq_some.mp (subset (n,d) (.head _))
      by_cases eq : n = key
      · subst n
        cases h : layout key d <;> cases xs.any found <;>
          simp [add,found,selected,member,h,declared_insert _ _ _ _ _ canonical]
      · have miss : found (n,d) = false := beq_eq_false_iff_ne.mpr eq
        rw [miss,Bool.false_or]
        cases h : layout n d <;> simp [add,eq,h,declared_insert _ _ _ _ _ canonical]
  rw [HashMap.fold_eq_foldl_toList,walk table.toList s (fun _ h => h)]
  cases h : table[key]? with
  | none => simp [selected,h]
  | some d =>
    have seen : table.toList.any found := List.any_eq_true.mpr
      ⟨(key,d),HashMap.mem_toList_iff_getElem?_eq_some.mpr h,by simp [found]⟩
    simp [seen,selected,h]

/-- A selector gets the same layout as projecting every prepared alias. -/
theorem selected_alias (scope : Thunk Vive.Source.Headers.Products) (name : String) :
    aliasLayout scope name = (scope.get.calls.aliasShapes scope.get.shapes).declared? name := by
  unfold aliasLayout Callables.aliasShapes
  dsimp only
  cases h : scope.get.calls.layoutScope? scope.get.shapes with
  | none => rfl
  | some types => exact (fold_declared _ _ scope.get.shapes name _ rfl).symm

private theorem savedLayout_eq (slots) : savedLayout lookup slots = lookup := by
  funext k
  unfold savedLayout
  split
  · rename_i cell hit; exact cell.get.property
  · rfl

theorem copies_eq (p : Prefix) (repeated : Bool) : p.codes repeated = p.codes := by
  simp only [Prefix.codes,savedLayout_eq,ite_self]

end ViveProofs.Parser.Family.Pass
