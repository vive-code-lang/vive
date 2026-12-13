-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Imports.Catalog

namespace ViveProofs.Imports
open Vive.Source
open Std

open Vive.Surface.Frame (Codes)

theorem overlay (base added : Codes) (name : String) :
    (base.includeDirect added).direct[name]? = (added.direct[name]? <|> base.direct[name]?) := by
  change (base.direct.insertMany added.direct)[name]? = _
  have eq : base.direct.insertMany added.direct = base.direct.insertMany added.direct.toList := by
    unfold HashMap.insertMany DHashMap.Const.insertMany
    congr 4
    unfold DHashMap.Internal.Raw₀.Const.insertMany
    simp only [HashMap.forIn_eq_forIn_toList]
  rw [eq]
  cases hit : added.direct[name]? with
  | some g =>
    exact HashMap.getElem?_insertMany_list_of_mem (beq_self_eq_true name)
      HashMap.distinct_keys_toList (HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)
  | none =>
    apply HashMap.getElem?_insertMany_list_of_contains_eq_false
    apply Bool.eq_false_iff.mpr
    intro present
    have bad := List.contains_iff_mem.mp present
    obtain ⟨⟨k,v⟩,mem,rfl⟩ := List.mem_map.mp bad
    rw [HashMap.mem_toList_iff_getElem?_eq_some,hit] at mem
    contradiction

end ViveProofs.Imports
