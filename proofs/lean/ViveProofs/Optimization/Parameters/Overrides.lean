-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas

namespace ViveProofs.Optimization.Parameters

namespace Overrides
open Std.DHashMap.Internal
variable [BEq α] [Hashable α]

private def raw (m : Std.HashMap α β) : Raw₀ α (fun _ => β) :=
  ⟨m.inner.val,m.inner.property.size_buckets_pos⟩

private def model (m : Std.HashMap α β) := toListModel m.inner.val.buckets

private theorem entry [LawfulBEq α] (m : Std.HashMap α β) (k : α) (v : β) : ⟨k,v⟩ ∈ model m ↔ m[k]? = some v := by
  change _ ↔ Std.DHashMap.Const.get? m.inner k = some v
  rw [Std.DHashMap.Const.get?_eq_get?,←Std.DHashMap.mem_toList_iff_get?_eq_some,Std.DHashMap.toList,Raw.toList_eq_toListModel]
  rfl

private theorem moves (m : Std.HashMap α β) (f : α → β → γ) :
    (model (m.map f)).Perm ((model m).map fun p => ⟨p.1,f p.1 p.2⟩) := Raw₀.toListModel_map (m := raw m)

private theorem selects (m : Std.HashMap α β) (f : α → β → Bool) :
    (model (m.filter f)).Perm ((model m).filter fun p => f p.1 p.2) := Raw₀.toListModel_filter (m := raw m)

variable [LawfulBEq α]

private theorem mapped (m : Std.HashMap α β) (f : α → β → γ) (k : α) (v : γ) :
    (m.map f)[k]? = some v ↔ ∃ x, m[k]? = some x ∧ f k x = v := by
  rw [←entry,(moves m f).mem_iff,List.mem_map]
  constructor
  · rintro ⟨⟨i,x⟩,hit,eq⟩
    have ek : i = k := congrArg Sigma.fst eq
    cases ek
    exact ⟨x,(entry _ _ _).mp hit,congrArg (fun p : Sigma (fun _ : α => γ) => p.snd) eq⟩
  · rintro ⟨x,hit,rfl⟩
    exact ⟨⟨k,x⟩,(entry _ _ _).mpr hit,rfl⟩

theorem map (m : Std.HashMap α β) (f : α → β → γ) (k : α) : (m.map f)[k]? = m[k]?.map (f k) := by
  cases old : m[k]? with
  | some x => exact (mapped ..).mpr ⟨x,old,rfl⟩
  | none =>
    cases hit : (m.map f)[k]? with
    | none => rfl
    | some y => obtain ⟨_,has,_⟩ := (mapped ..).mp hit; rw [old] at has; cases has

theorem keep (m : Std.HashMap α β) (f : α → β → Bool) (k : α) (v : β) :
    (m.filter f)[k]? = some v ↔ m[k]? = some v ∧ f k v := by
  rw [←entry,(selects m f).mem_iff,List.mem_filter,entry]

theorem filter (m : Std.HashMap α β) (f : α → β → Bool) (k : α) :
    (m.filter f)[k]? = m[k]?.filter (f k) := by
  cases hit : (m.filter f)[k]? with
  | some x => obtain ⟨present,yes⟩ := (keep ..).mp hit; simp [present,yes,Option.filter]
  | none =>
    cases old : m[k]? with
    | none => rfl
    | some x =>
      by_cases yes : f k x
      · have found := (keep m f k x).mpr ⟨old,yes⟩
        rw [hit] at found; cases found
      · simp [yes,Option.filter]

end Overrides

end ViveProofs.Optimization.Parameters
