-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Inventory

/-! Merging two symbol tables gives each incoming entry precedence over the previous table. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

variable {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]

omit [LawfulBEq α] in
private theorem as_list (m n : Std.HashMap α β) : m.insertMany n = m.insertMany n.toList := by
  simp only [Std.HashMap.insertMany,Std.DHashMap.Const.insertMany,Std.DHashMap.Internal.Raw₀.Const.insertMany,
    Std.HashMap.forIn_eq_forIn_toList]

theorem merged (m n : Std.HashMap α β) (k : α) : (m.insertMany n)[k]? = (n[k]? <|> m[k]?) := by
  rw [as_list]
  cases h : n[k]? with
  | none =>
    apply Std.HashMap.getElem?_insertMany_list_of_contains_eq_false
    simp [Std.HashMap.map_fst_toList_eq_keys,Std.HashMap.mem_keys,Std.HashMap.mem_iff_contains,
      Std.HashMap.contains_eq_isSome_getElem?,h]
  | some x =>
    apply Std.HashMap.getElem?_insertMany_list_of_mem (k := k) (by simp)
    · have good := Std.HashMap.distinct_keys (m := n)
      rwa [←Std.HashMap.map_fst_toList_eq_keys,List.pairwise_map] at good
    · exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h


end Navigation

end ViveProofs.Diagnostics.Editor
