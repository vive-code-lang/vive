-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Archive.Header
import ViveProofs.Inference.Package.Archive.Names
import ViveProofs.Json.Decode

/-! The producer emits exactly one row with the name, declaring
    origin, and required source text of each scheme. The output
    depends only on the origin and the map from names to text. -/

namespace ViveProofs.Inference.Package.Archive

open Vive.Surface

open Vive.Surface.Package (Interface SourceScheme schemeRow)

@[simp] theorem name (origin n src : String) : (schemeRow origin n src).getObjValAs? String "name" = .ok n := by
  have h : Json.field? (schemeRow origin n src) "name" = some (.str n) := by rw [schemeRow,Json.get];rfl
  rw [Json.decoded h];rfl

@[simp] theorem origin (o n src : String) : (schemeRow o n src).getObjValAs? String "origin" = .ok o := by
  have h : Json.field? (schemeRow o n src) "origin" = some (.str o) := by rw [schemeRow,Json.get];rfl
  rw [Json.decoded h];rfl

@[simp] theorem source (o n src : String) : (schemeRow o n src).getObjValAs? String "source" = .ok src := by
  have h : Json.field? (schemeRow o n src) "source" = some (.str src) := by rw [schemeRow,Json.get];rfl
  rw [Json.decoded h];rfl

def rowAt (m : Interface) (n : String) := schemeRow m.origin n m.schemes[n]!.source

def Entry (m : Interface) (row : Lean.Json) :=
  ∃ n : String, ∃ t, m.schemes[n]? = some t ∧ row = schemeRow m.origin n t.source

theorem rows (m : Interface) : m.schemeRows.toList = (names m).map (rowAt m) := rfl

theorem ordered_keys (m : Interface) : m.schemeRows.toList.map (·.getObjValAs? String "name") = (names m).map .ok := by
  simp [rows,List.map_map,Function.comp_def,rowAt]

theorem size (m : Interface) : m.schemeRows.size = m.schemes.size := by
  rw [←Array.length_toList,rows]
  simp [names]

theorem empty_iff (m : Interface) : m.schemeRows.isEmpty = true ↔ m.schemes.isEmpty = true := by
  rw [Array.isEmpty_iff_size_eq_zero, size, Std.HashMap.isEmpty_eq_size_eq_zero,beq_iff_eq]

theorem entry_iff (m : Interface) (row : Lean.Json) : row ∈ m.schemeRows ↔ Entry m row := by
  rw [←Array.mem_toList,rows,List.mem_map]
  constructor
  · rintro ⟨n,mem,rfl⟩
    have has : m.schemes[n]?.isSome := by simpa using (names_iff m n).mp mem
    obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp has
    exact ⟨n,t,hit,by rw [rowAt,stored hit]⟩
  · rintro ⟨n,t,hit,rfl⟩
    have has : m.schemes[n]?.isSome := by simp [hit]
    exact ⟨n,(names_iff m n).mpr (by simpa using has),by rw [rowAt,stored hit]⟩

theorem text_at (m : Interface) (n : String) (mem : n ∈ names m) :
    textAt m n = some m.schemes[n]!.source := by
  have has : m.schemes[n]?.isSome := by simpa using (names_iff m n).mp mem
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp has
  simp [textAt,hit,stored hit]

theorem deterministic (p q : Interface) (owner : p.origin = q.origin) (same : textAt p = textAt q) :
    p.schemeRows = q.schemeRows := by
  have keys := same_names p q (fun k => by rw [←names_iff,←names_iff,←text_iff,←text_iff,same])
  rw [← Array.toList_inj,rows,rows,←keys]
  apply List.map_congr_left
  intro k mem
  have left := text_at p k mem
  rw [same,text_at q k (keys ▸ mem)] at left
  simp only [rowAt,owner,Option.some.inj left]

end ViveProofs.Inference.Package.Archive
