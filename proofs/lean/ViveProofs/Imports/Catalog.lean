-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module
import ViveProofs.Codes
import ViveProofs.Imports.Closure

namespace ViveProofs.Imports
open Vive.Source
open Vive.Source.Reachable
open Vive.Surface.Frame (CodeGroup)
open Std

abbrev Headers := HashMap String FrameInterface
def exports (headers : Headers) (origin name : String) := (headers.getD origin {}).codes.direct[name]?

/-- Each indexed family has exactly one originating file and declaration. -/
def Catalog (headers : Headers) (origins : CodeOrigins) : Prop :=
  ∀ name file g, origins[name]? = some (file,g) ↔ exports headers file name = some g

private theorem wrote (index : CodeOrigins) (file name : String) (g : CodeGroup)
    (entries : List (String × CodeGroup))
    (known : (name,g) ∈ entries ∨ index[name]? = some (file,g))
    (same : ∀ h, (name,h) ∈ entries → h = g) :
    (entries.foldl (fun out p => out.insert p.1 (file,p.2)) index)[name]? = some (file,g) := by
  induction entries generalizing index with
  | nil => simpa using known
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    rw [List.foldl_cons]
    apply ih _ ?_ (fun h mem => same h (List.mem_cons_of_mem _ mem))
    by_cases eq : k = name
    · subst k
      have v_eq := same v (List.mem_cons_self ..)
      right
      simp [v_eq]
    · simp [HashMap.getElem?_insert,eq,Ne.symm eq] at known ⊢
      exact known

private theorem unwritten (index : CodeOrigins) (file name : String)
    (entries : List (String × CodeGroup)) (free : ∀ h, (name,h) ∉ entries) :
    (entries.foldl (fun out p => out.insert p.1 (file,p.2)) index)[name]? = index[name]? := by
  induction entries generalizing index with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨k,v⟩
    have other : k ≠ name := by intro eq; subst k; exact free v (List.mem_cons_self ..)
    rw [List.foldl_cons,ih _ (fun h mem => free h (List.mem_cons_of_mem _ mem))]
    simp [HashMap.getElem?_insert,other]

theorem added (origins : CodeOrigins) (file : String) (provider : FrameInterface) (name : String) :
    (origins.addProvider file provider)[name]? =
      (provider.codes.direct[name]?.map (file,·) <|> origins[name]?) := by
  unfold CodeOrigins.addProvider
  rw [HashMap.fold_eq_foldl_toList]
  cases hit : provider.codes.direct[name]? with
  | none =>
    exact unwritten _ _ _ _ (fun h mem => by
      have := HashMap.mem_toList_iff_getElem?_eq_some.mp mem
      rw [hit] at this; contradiction)
  | some g =>
    exact wrote _ _ _ _ _ (.inl (HashMap.mem_toList_iff_getElem?_eq_some.mpr hit))
      (fun _ mem => Option.some.inj ((HashMap.mem_toList_iff_getElem?_eq_some.mp mem).symm.trans hit))

theorem Catalog.empty : Catalog {} {} := by
  intro name file g
  simp [exports]

theorem Catalog.include (cat : Catalog headers index) (fresh : file ∉ headers)
    (disjoint : ∀ k, k ∈ provider.codes.direct → k ∉ index) :
    Catalog (headers.insert file provider) (index.addProvider file provider) := by
  intro name source g
  rw [added]
  cases read : provider.codes.direct[name]? with
  | none =>
    change index[name]? = _ ↔ _
    rw [cat name source g]
    by_cases eq : file = source
    · subst source
      simp [exports,HashMap.getD_eq_fallback fresh,read]
    · simp [exports,HashMap.getD_insert,eq]
  | some value =>
    have absent : index[name]? = none := HashMap.getElem?_eq_none (disjoint name (by
      rw [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,read]; rfl))
    by_cases eq : file = source
    · subst source
      simp [exports,read]
    · have old : ¬ exports headers source name = some g := by rw [← cat,absent]; simp
      simp [exports,HashMap.getD_insert,eq] at *
      exact old

end ViveProofs.Imports
