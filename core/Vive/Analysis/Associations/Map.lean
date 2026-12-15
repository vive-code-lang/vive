-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas
import Std.Data.HashMap.AdditionalOperations

namespace Vive.Analysis.Associations
open Std.DHashMap.Internal

private theorem map_list [BEq α] [Hashable α] (t : Std.HashMap α β) (f : α → β → γ) :
    (t.map f).toList.Perm (t.toList.map (fun r => (r.1,f r.1 r.2))) := by
  let m : Raw₀ α (fun _ => β) := ⟨t.inner.1,t.inner.2.size_buckets_pos⟩
  have perm := (Raw₀.toListModel_map (m := m) (f := f)).map (fun ⟨k,v⟩ => (k,v))
  simpa [Std.HashMap.toList,Std.DHashMap.Const.toList,Raw.Const.toList_eq_toListModel_map,
    List.map_map,Function.comp_def] using perm

/-- Mapping payloads preserves the key of every successful lookup and
    leaves absent keys absent. -/
theorem lookup_map [BEq α] [LawfulBEq α] [Hashable α] (t : Std.HashMap α β) (f : α → β → γ) (k : α) :
    (t.map f)[k]? = t[k]?.map (f k) := by
  ext v
  rw [Option.mem_def,Option.mem_def,←Std.HashMap.mem_toList_iff_getElem?_eq_some,(map_list t f).mem_iff]
  simp [List.mem_map,Prod.exists,Option.map_eq_some',and_left_comm,exists_and_left]

end Vive.Analysis.Associations
