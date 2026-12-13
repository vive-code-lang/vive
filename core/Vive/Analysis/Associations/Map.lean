-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.DHashMap.Internal.WF
import Std.Data.HashMap.Lemmas
import Std.Data.HashMap.AdditionalOperations

namespace Vive.Analysis.Associations
open Std.DHashMap.Internal

private theorem map_list [BEq α] [Hashable α] (t : Std.HashMap α β) (f : α → β → γ) :
    (t.map f).toList.Perm (t.toList.map (fun r => (r.1,f r.1 r.2))) := by
  let m : Raw₀ α (fun _ => β) := ⟨t.inner.1,t.inner.2.size_buckets_pos⟩
  change (Std.DHashMap.Raw.Const.toList (m.map f).1).Perm ((Std.DHashMap.Raw.Const.toList m.1).map _)
  rw [Raw.Const.toList_eq_toListModel_map,Raw.Const.toList_eq_toListModel_map]
  have perm := (Raw₀.toListModel_map (m := m) (f := f)).map (fun ⟨k,v⟩ => (k,v))
  simpa [List.map_map,Function.comp_def] using perm

/-- Mapping payloads preserves the key of every successful lookup and
    leaves absent keys absent. -/
theorem lookup_map [BEq α] [LawfulBEq α] [Hashable α] (t : Std.HashMap α β) (f : α → β → γ) (k : α) :
    (t.map f)[k]? = t[k]?.map (f k) := by
  apply Option.ext
  intro v
  change (t.map f)[k]? = some v ↔ t[k]?.map (f k) = some v
  rw [←Std.HashMap.mem_toList_iff_getElem?_eq_some,(map_list t f).mem_iff,List.mem_map,Option.map_eq_some']
  constructor
  · rintro ⟨⟨n,a⟩,mem,key⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj key
    exact ⟨a,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,rfl⟩
  · rintro ⟨a,hit,rfl⟩
    exact ⟨(k,a),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit,rfl⟩

end Vive.Analysis.Associations
