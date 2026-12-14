-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Exports
import ViveProofs.HashMaps
import ViveProofs.Lists

/-! An import qualifier cannot change a short nominal binding. Of
    the provider's exports, only exact selections can affect it. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileExports ExportIndex ImportScope Symbols QualifiedImports)
open Std (HashMap)

theorem selected_type (dst src : FileExports) (name label key : String) :
    (dst.select src name label).nominals[key]? =
      if label = key then src.nominals[name]? <|> dst.nominals[key]? else dst.nominals[key]? := by
  change ((src.nominals[name]?).elim dst.nominals (dst.nominals.insert label))[key]? = _
  cases src.nominals[name]? <;> by_cases eq : label = key <;> simp [eq,Option.elim,HashMap.getElem?_insert]

private theorem preserve {α β γ : Type} {base : α} (put : α → β → α) (f : α → γ) (xs : List β)
    (stable : ∀ row ∈ xs, ∀ acc, f (put acc row) = f acc) : f (xs.foldl put base) = f base := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun a mem => stable a (.tail _ mem)),stable x (.head _)]

theorem qualified_type (dst src : FileExports) (alias key : String) (short : '.' ∉ key.toList) :
    (dst.qualify src alias).nominals[key]? = dst.nominals[key]? := by
  let put := fun (out : Symbols) (n v : String) =>
    out.insert (if n.startsWith ".." then ".." ++ alias ++ "." ++ n.drop 2 else alias ++ "." ++ n) v
  change (src.nominals.fold put dst.nominals)[key]? = _
  rw [HashMap.fold_eq_foldl_toList]
  apply preserve _ (fun (acc : Symbols) => acc[key]?)
  rintro ⟨n,v⟩ _ acc
  have diff : (if n.startsWith ".." then ".." ++ alias ++ "." ++ n.drop 2 else alias ++ "." ++ n) ≠ key := by
    intro same
    apply short
    rw [←same]
    split <;> simp [String.toList]
  simp [put,HashMap.getElem?_insert,diff]

private theorem lookup_smaller (a b : HashMap String α) (k : String) :
    (a.fold (fun out n v => out.insertIfNew n v) b)[k]? = (b[k]? <|> a[k]?) := by
  rw [HashMap.fold_eq_foldl_toList]
  have extend (xs : List (String × α)) (slots : HashMap String α) :
      (xs.foldl (fun out x => out.insertIfNew x.1 x.2) slots)[k]? = (slots[k]? <|> xs.lookup k) := by
    induction xs generalizing slots with
    | nil => simp
    | cons row xs ih =>
      obtain ⟨j,v⟩ := row
      simp only [List.foldl_cons,List.lookup_cons,ih,HashMap.getElem?_insertIfNew]
      by_cases eq : k = j
      · subst k
        simp only [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?]
        cases slots[j]? <;> simp
      · simp [beq_eq_false_iff_ne.mpr eq,Ne.symm eq]
  rw [extend]
  have look : a.toList.lookup k = a[k]? := by
    have keys : (a.toList.map Prod.fst).Nodup := by
      simpa only [List.Nodup,List.pairwise_map,beq_eq_false_iff_ne] using (HashMap.distinct_keys_toList (m:=a))
    apply Option.ext
    intro v
    exact (Lists.lookup_iff keys).trans HashMap.mem_toList_iff_getElem?_eq_some
  rw [look]
theorem overlay (dest src : HashMap String α) (key : String) :
    (FileExports.overlay dest src)[key]? = (src[key]? <|> dest[key]?) := by
  unfold FileExports.overlay
  split
  · rw [HashMap.getElem?_of_isEmpty ‹src.isEmpty›]; rfl
  split
  · rw [HashMap.getElem?_of_isEmpty ‹dest.isEmpty›]
    cases src[key]? <;> rfl
  split
  · exact lookup_smaller dest src key
  · exact HashMaps.lookup_union dest src key

private theorem qualified_view (shared : QualifiedImports units) (dst : FileExports) (alias dep key : String)
    (short : '.' ∉ key.toList) :
    (shared.add dst alias dep).nominals[key]? = dst.nominals[key]? := by
  unfold QualifiedImports.add
  split
  · exact qualified_type _ _ _ _ short
  · rename_i api _
    rw [api.property]
    change (FileExports.overlay dst.nominals (({} : FileExports).qualify _ alias).nominals)[key]? = _
    rw [overlay,qualified_type _ _ _ _ short]
    simp

def offer (units : ExportIndex) (key : String) (d : Vive.Source.Selection) :=
  if d.local_ = key then (units.getD d.source {}).nominals[d.name]? else none

private def takeLast (old new : Option String) := new <|> old

theorem binding (scope : ImportScope) (units : ExportIndex) (own : FileExports) (short : '.' ∉ key.toList)
    (shared : QualifiedImports units := {}) :
    (scope.bind units own shared).nominals[key]? =
      (scope.selected.toList.map (offer units key)).foldl takeLast own.nominals[key]? := by
  let qualified := scope.qualifiers.fold shared.add own
  let read := fun (acc : FileExports) => acc.nominals[key]?
  have same : read qualified = read own := by
    unfold qualified
    rw [HashMap.fold_eq_foldl_toList]
    exact preserve _ read _ (fun _ _ _ => qualified_view _ _ _ _ key short)
  let use_ := fun (out : FileExports) (d : Vive.Source.Selection) =>
    out.select (units.getD d.source {}) d.name d.local_
  change read (scope.selected.foldl use_ qualified) = _
  rw [←Array.foldl_toList,List.foldl_map]
  change _ = scope.selected.toList.foldl _ (read own)
  rw [←same]
  symm
  apply List.foldl_hom read
  intro out d
  simp only [read,use_,takeLast,offer,selected_type]
  split <;> rfl

/-- Short nominal lookup before the independent collision check. -/
theorem lexical_type (scope : ImportScope) (units : ExportIndex) (base own : FileExports)
    (short : '.' ∉ key.toList) (shared : QualifiedImports units := {}) :
    ((scope.bind units base shared).merge own).nominals[key]? =
      (own.nominals[key]? <|> (scope.selected.toList.map (offer units key)).foldl takeLast base.nominals[key]?) := by
  change (FileExports.overlay (scope.bind units base shared).nominals own.nominals)[key]? = _
  rw [overlay,binding scope units base short shared]

/-- Adding exports leaves an existing short name unchanged if the
    explicitly selected identity for that name stays the same. -/
theorem stable_type (scope : ImportScope) (own : FileExports) (short : '.' ∉ key.toList)
    (same : ∀ d ∈ scope.selected, d.local_ = key →
      (a.getD d.source {}).nominals[d.name]? = (b.getD d.source {}).nominals[d.name]?)
    (left : QualifiedImports a := {}) (right : QualifiedImports b := {}) :
    (scope.bind a own left).nominals[key]? = (scope.bind b own right).nominals[key]? := by
  rw [binding _ _ _ short left,binding _ _ _ short right]
  have eq : scope.selected.toList.map (offer a key) = scope.selected.toList.map (offer b key) := by
    apply List.map_congr_left
    intro d hit
    unfold offer
    split
    · exact same d (Array.mem_toList.mp hit) (by assumption)
    · rfl
  rw [eq]

theorem local_type (scope : ImportScope) (own : FileExports) (short : '.' ∉ key.toList)
    (free : ∀ d ∈ scope.selected, d.local_ ≠ key) (shared : QualifiedImports units := {}) :
    (scope.bind units own shared).nominals[key]? = own.nominals[key]? := by
  rw [binding _ _ _ short shared,List.foldl_map]
  apply preserve _ id
  exact fun d mem _ => by simp [takeLast,offer,free d (Array.mem_toList.mp mem)]

private theorem chosen (ids : List (Option String)) (hit : init = some target ∨ some target ∈ ids)
    (unique : ∀ x ∈ ids, x = none ∨ x = some target) : ids.foldl takeLast init = some target := by
  induction ids generalizing init with
  | nil => simpa using hit
  | cons a xs ih =>
    rw [List.foldl_cons]
    refine ih ?_ (fun x mem => unique x (.tail _ mem))
    rcases unique a (.head _) with rfl | rfl
    · simpa [takeLast] using hit
    · exact .inl rfl

/-- A unique selection binds the provider's original type, regardless
    of qualifier order, sibling names or the chosen local spelling. -/
theorem exact_type (scope : ImportScope) (units : ExportIndex) (own : FileExports) (d : Vive.Source.Selection)
    (selected : d ∈ scope.selected) (short : '.' ∉ d.local_.toList)
    (unique : ∀ e ∈ scope.selected, e.local_ = d.local_ → e = d)
    (found : (units.getD d.source {}).nominals[d.name]? = some target)
    (shared : QualifiedImports units := {}) :
    (scope.bind units own shared).nominals[d.local_]? = some target := by
  rw [binding _ _ _ short shared]
  have eq : offer units d.local_ d = some target := by simp [offer,found]
  apply chosen _ (.inr (List.mem_map.mpr ⟨d,Array.mem_toList.mpr selected,eq⟩))
  intro x hit
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
  by_cases same : e.local_ = d.local_
  · rw [unique e (Array.mem_toList.mp mem) same]; exact .inr eq
  · exact .inl (by simp [offer,same])

end ViveProofs.CoreSyntax.Import
