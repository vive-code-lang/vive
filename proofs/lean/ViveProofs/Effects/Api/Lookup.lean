-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Separate
import ViveProofs.Effects.Api.Selection
import ViveProofs.Surface.CheckedIndex

namespace ViveProofs.Effects.Api
open Vive.Surface
open Driver (Interface)
open Link (DistinctFunctions Separate unique_key)

theorem table_get {i : Interface} (distinct : DistinctFunctions i.checked) (mem : row ∈ i.checked.functions) :
    (table i)[row.decl.name.text]? = some row := by
  have key := (Surface.CheckedIndex.named i.checked.functions row.decl.name.text).mpr ⟨row,mem,rfl⟩
  have exists_ : ((table i)[row.decl.name.text]?).isSome := by simp [table,key]
  obtain ⟨f,hit⟩ := Option.isSome_iff_exists.mp exists_
  obtain ⟨seen,name⟩ := Surface.CheckedIndex.member hit
  have same := unique_key (fun r : CheckedFunction => r.decl.name.text) _ distinct
    (Array.mem_toList.mpr seen) (Array.mem_toList.mpr mem) name
  exact hit.trans (congrArg some same)

private theorem find {m : CheckedModule} (distinct : DistinctFunctions m) (mem : row ∈ m.functions) :
    m.functions.find? (fun f => f.decl.name.text == row.decl.name.text) = some row := by
  let match_ := fun (f : CheckedFunction) => f.decl.name.text == row.decl.name.text
  have exists_ : (m.functions.find? match_).isSome := Array.find?_isSome.mpr ⟨row,mem,by simp [match_]⟩
  obtain ⟨fn,some_⟩ := Option.isSome_iff_exists.mp exists_
  have here := Array.mem_of_find?_eq_some some_
  have chosen := Array.find?_some some_
  have eq : fn.decl.name.text = row.decl.name.text := beq_iff_eq.mp chosen
  have same := unique_key (fun r : CheckedFunction => r.decl.name.text) _ distinct
    (Array.mem_toList.mpr here) (Array.mem_toList.mpr mem) eq
  exact some_.trans (congrArg some same)

theorem lookup {i : Interface} (unique : DistinctFunctions i.checked) (mem : row ∈ i.checked.functions)
    (key : i.publicNames[n]? = some row.decl.name.text) : i.lookup n = .ok row := by
  simp [Interface.lookup,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.contains_eq_isSome_getElem?,key,find unique mem]
  rfl

theorem no_scheme {i : Interface} (apart : Separate i.checked) (mem : row ∈ i.checked.functions)
    (key : i.publicNames[n]? = some row.decl.name.text) : scheme? i n = none := by
  simp only [scheme?,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.contains_eq_isSome_getElem?,key,
    Option.isSome_some,Option.getD_some,↓reduceIte]
  apply Std.HashMap.getElem?_ofList_of_contains_eq_false
  simp [List.map_map,Function.comp_def]
  exact fun _ here => apart _ mem _ here

def Requested (request : Option String) (name : String) := request = none ∨ request = some name

/-- The independently described selection rule follows the public
    lookup of an unambiguous concrete procedure. -/
theorem selects {i : Interface} (unique : DistinctFunctions i.checked) (apart : Separate i.checked)
    (mem : row ∈ i.checked.functions) (key : i.publicNames[n]? = some row.decl.name.text) (asked : Requested request n) :
    Selected i request n row := by
  rcases asked with rfl|rfl
  · exact ⟨_,key,table_get unique mem⟩
  · exact ⟨rfl,no_scheme apart mem key,lookup unique mem key⟩

end ViveProofs.Effects.Api
