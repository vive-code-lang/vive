-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap
import ViveProofs.Parser.Family.Scope.Order

/-! The standard hash-map union used for provider overlays gives
    the new environment precedence at every key it supplies. -/
namespace ViveProofs.Parser.Family
open Std (HashMap)

namespace Scope

private theorem many (base : HashMap String α) (xs : List (String × α)) :
    xs.foldl (fun out pair => out.insert pair.1 pair.2) base = base.insertMany xs := by
  induction xs generalizing base with
  | nil => simp
  | cons pair xs ih => cases pair; rw [List.foldl_cons,HashMap.insertMany_cons,ih]

theorem overlay (base added : HashMap String α) (name : String) :
    (base.union added)[name]? = (added[name]? <|> base[name]?) := by
  rw [HashMap.union,HashMap.fold_eq_foldl_toList,many]
  cases hit : added[name]? with
  | some v =>
    exact HashMap.getElem?_insertMany_list_of_mem (beq_self_eq_true name)
      HashMap.distinct_keys_toList (HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)
  | none =>
    apply HashMap.getElem?_insertMany_list_of_contains_eq_false
    apply Bool.eq_false_iff.mpr
    intro present
    obtain ⟨⟨k,v⟩,mem,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp present)
    rw [HashMap.mem_toList_iff_getElem?_eq_some,hit] at mem; contradiction

end Scope

end ViveProofs.Parser.Family
