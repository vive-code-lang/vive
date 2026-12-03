-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Open

/-! The source snapshot contains exactly the current texts of the open documents. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

open Vive.Editor

namespace Buffers
open Std.DHashMap.Internal

private def raw (m : Std.HashMap String α) : Raw₀ String (fun _ => α) :=
  ⟨m.inner.1,m.inner.2.size_buckets_pos⟩

private def pair (p : Sigma (fun _ : String => α)) := (p.1,p.2)

private theorem list (m : Std.HashMap String α) : m.toList = (toListModel (raw m).1.buckets).map pair :=
  Raw.Const.toList_eq_toListModel_map

private theorem permutation (m : Std.HashMap String α) (f : String → α → β) :
    (m.map f).toList.Perm (m.toList.map (fun p => (p.1,f p.1 p.2))) := by
  have h := Raw₀.toListModel_map (m := raw m) (f := f) (δ := fun _ => β)
  have out := h.map pair
  simp only [list,List.map_map]
  simp only [List.map_map] at out
  exact out

theorem map (m : Std.HashMap String α) (f : String → α → β) (path : String) :
    (m.map f)[path]? = m[path]?.map (f path) := by
  apply Option.ext
  intro text
  change (m.map f)[path]? = some text ↔ m[path]?.map (f path) = some text
  rw [←Std.HashMap.mem_toList_iff_getElem?_eq_some,(permutation m f).mem_iff,Option.map_eq_some']
  constructor
  · intro hit
    obtain ⟨⟨k,v⟩,mem,eq⟩ := List.mem_map.mp hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨v,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,rfl⟩
  · rintro ⟨v,ok,rfl⟩
    exact List.mem_map.mpr ⟨(path,v),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ok,rfl⟩

theorem texts (s : Server) (path : String) :
    s.texts[path]? = s.docs[path]?.map (fun f => f.index.doc.map.source) := map ..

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
