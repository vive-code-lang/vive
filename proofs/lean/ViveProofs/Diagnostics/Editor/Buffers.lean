-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations.Map
import ViveProofs.Diagnostics.Editor.Open

/-! The source snapshot contains exactly the current texts of the open documents. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

open Vive.Editor

namespace Buffers

theorem texts (s : Server) (path : String) :
    s.texts[path]? = s.docs[path]?.map (fun f => f.index.doc.map.source) := Vive.Analysis.Associations.lookup_map ..

theorem active {s : Server} {path : String} (hit : s.docs[path]? = some f) :
    s.texts[path]? = some f.index.doc.map.source := by rw [texts,hit];rfl

theorem absent {s : Server} {path : String} (hit : s.docs[path]? = none) :
    s.texts[path]? = none := by rw [texts,hit];rfl

/-- Physical loading passes the open buffers through a list of
    supplied texts. Its reverse-priority map has the same bindings. -/
theorem restored (m : Std.HashMap String α) {path : String} (hit : m[path]? = some v) :
    (Std.HashMap.ofList m.toList.reverse)[path]? = some v := by
  have distinct : (m.toList.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse,Std.HashMap.map_fst_toList_eq_keys]
    apply (List.reverse_perm _).nodup_iff.mpr
    simpa [List.Nodup] using (Std.HashMap.distinct_keys (m := m))
  refine Std.HashMap.getElem?_ofList_of_mem (k := path) (by simp) ?_ ?_
  · rw [List.Nodup,List.pairwise_map] at distinct
    simpa using distinct
  · exact List.mem_reverse.mpr (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)

theorem restored_eq (m : Std.HashMap String α) (path : String) :
    (Std.HashMap.ofList m.toList.reverse)[path]? = m[path]? := by
  cases h : m[path]? with
  | some x => exact restored m h
  | none =>
    apply Std.HashMap.getElem?_ofList_of_contains_eq_false
    simp [Std.HashMap.map_fst_toList_eq_keys,Std.HashMap.mem_keys,Std.HashMap.mem_iff_contains,
      Std.HashMap.contains_eq_isSome_getElem?,h]

end Buffers

end ViveProofs.Diagnostics.Editor
