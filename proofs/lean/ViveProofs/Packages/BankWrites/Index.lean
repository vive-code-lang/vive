-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.DHashMap.Internal.WF
import Std.Data.HashMap.Lemmas
import Std.Data.HashMap.AdditionalOperations

/-! Mapping the indexed procedure table adds cached analysis rows at
    the same names. The pinned hash map exposes its bucket model. -/
namespace ViveProofs.Packages.BankWrites
open Std.DHashMap.Internal

private theorem map_list [BEq α] [Hashable α] (t : Std.HashMap α β) (f : α → β → γ) :
    (t.map f).toList.Perm (t.toList.map (fun r => (r.1,f r.1 r.2))) := by
  let m : Raw₀ α (fun _ => β) := ⟨t.inner.1,t.inner.2.size_buckets_pos⟩
  change (Std.DHashMap.Raw.Const.toList (m.map f).1).Perm ((Std.DHashMap.Raw.Const.toList m.1).map _)
  rw [Raw.Const.toList_eq_toListModel_map,Raw.Const.toList_eq_toListModel_map]
  have perm := (Raw₀.toListModel_map (m := m) (f := f)).map (fun ⟨k,v⟩ => (k,v))
  simpa [List.map_map,Function.comp_def] using perm

theorem mapped [BEq α] [LawfulBEq α] [Hashable α] (t : Std.HashMap α β) (f : α → β → γ) (k : α) :
    (t.map f)[k]? = (t[k]?).map (f k) := by
  have found (v) : (t.map f)[k]? = some v ↔ ∃ a, t[k]? = some a ∧ f k a = v := by
    rw [←Std.HashMap.mem_toList_iff_getElem?_eq_some,(map_list t f).mem_iff,List.mem_map]
    constructor
    · rintro ⟨⟨n,a⟩,m,key⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj key
      exact ⟨a,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp m,rfl⟩
    · rintro ⟨a,h,rfl⟩
      exact ⟨(k,a),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h,rfl⟩
  cases e : t[k]? with
  | some a => exact (found _).mpr ⟨a,e,rfl⟩
  | none =>
    cases got : (t.map f)[k]? with
    | none => rfl
    | some x =>
      obtain ⟨_,q,_⟩ := (found x).mp got
      rw [e] at q
      cases q

end ViveProofs.Packages.BankWrites
