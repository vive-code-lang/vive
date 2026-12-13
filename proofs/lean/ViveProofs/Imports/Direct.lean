-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Imports.Catalog

namespace ViveProofs.Imports
open Vive.Source
open Std

open Vive.Surface.Frame (Codes)

theorem overlay (base added : Codes) (name : String) :
    (base.includeDirect added).direct[name]? = (added.direct[name]? <|> base.direct[name]?) := by
  unfold Codes.includeDirect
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
