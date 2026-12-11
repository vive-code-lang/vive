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

private theorem selects (m : Std.HashMap α β) (f : α → β → Option γ) :
    (model (m.filterMap f)).Perm ((model m).filterMap fun row => (f row.1 row.2).map (fun v => ⟨row.1,v⟩)) :=
  Raw₀.toListModel_filterMap (m:=raw m)

/-- A key survives exactly when its old value has a replacement. -/
theorem filterMap [LawfulBEq α] (m : Std.HashMap α β) (f : α → β → Option γ) (k : α) :
    (m.filterMap f)[k]? = m[k]?.bind (f k) := by
  apply Option.ext
  intro v
  change (m.filterMap f)[k]? = some v ↔ m[k]?.bind (f k) = some v
  rw [←entry,(selects m f).mem_iff,List.mem_filterMap,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨i,x⟩,present,hit⟩
    obtain ⟨w,found,eq⟩ := Option.map_eq_some'.mp hit
    have key : i = k := congrArg Sigma.fst eq
    have value : w = v := congrArg (fun p : Sigma (fun _ : α => γ) => p.snd) eq
    cases key; cases value
    exact ⟨x,(entry _ _ _).mp present,found⟩
  · rintro ⟨x,present,hit⟩
    exact ⟨⟨k,x⟩,(entry _ _ _).mpr present,by simp [hit]⟩

end Overrides

end ViveProofs.Optimization.Parameters
