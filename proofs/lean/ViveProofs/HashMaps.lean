-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables

/-! A provider replaces exactly the keys it supplies. -/
namespace ViveProofs.HashMaps
open Std

variable {κ : Type u} {α : Type v} [BEq κ] [Hashable κ]

theorem insertMany_union (base added : HashMap κ α) : base.insertMany added = base.union added := by
  rw [HashMap.union,HashMap.fold_eq_foldl_toList,←Vive.Analysis.insertMany_foldl]
  simp only [HashMap.insertMany,DHashMap.Const.insertMany,DHashMap.Internal.Raw₀.Const.insertMany,
    HashMap.forIn_eq_forIn_toList]

theorem lookup_union [LawfulBEq κ] (base added : HashMap κ α) (key : κ) :
    (base.union added)[key]? = (added[key]? <|> base[key]?) := by
  rw [HashMap.union,HashMap.fold_eq_foldl_toList,←Vive.Analysis.insertMany_foldl]
  cases hit : added[key]? with
  | some v =>
    exact HashMap.getElem?_insertMany_list_of_mem (beq_self_eq_true key)
      HashMap.distinct_keys_toList (HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)
  | none =>
    apply HashMap.getElem?_insertMany_list_of_contains_eq_false
    simp [HashMap.map_fst_toList_eq_keys,HashMap.mem_keys,HashMap.mem_iff_contains,
      HashMap.contains_eq_isSome_getElem?,hit]

theorem lookup_insertMany [LawfulBEq κ] (base added : HashMap κ α) (key : κ) :
    (base.insertMany added)[key]? = (added[key]? <|> base[key]?) := by
  rw [insertMany_union,lookup_union]

end ViveProofs.HashMaps
