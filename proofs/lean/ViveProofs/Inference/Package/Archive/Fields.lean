-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Archive.Rows

/-! The logical API contains its complete required definition array
    exactly when it has numeric schemes. Any change in a scheme’s
    authored definition changes this compiler input. -/

namespace ViveProofs.Inference.Package.Archive

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Interface SourceScheme schemeRow)
open Json.Carries (append_when insert_when set_when)

def field (rows : Array Lean.Json) : Option Lean.Json := if rows.isEmpty then none else some (.arr rows)

theorem required_field (m : Interface) : Json.field? m.api "sourceSchemes" = field m.schemeRows := by
  suffices h : Json.Carries "sourceSchemes" (field m.schemeRows) m.api from h.2
  unfold Interface.api Interface.encode field
  dsimp only [Id.run,Bind.bind,Pure.pure]
  repeat' first | apply insert_when | apply append_when | apply set_when | decide
  refine ⟨Json.object _,?_⟩
  rw [Json.get]
  rfl

private theorem value {j : Lean.Json} : j.getObjVal? k = .ok v ↔ Json.field? j k = some v := by
  unfold Json.field?
  cases j.getObjVal? k <;> simp [Except.toOption]

theorem emitted (m : Interface) (v : Lean.Json) :
    m.api.getObjVal? "sourceSchemes" = .ok v ↔ ¬m.schemes.isEmpty ∧ v = .arr m.schemeRows := by
  rw [value,required_field,field]
  rw [←empty_iff]
  by_cases empty : m.schemeRows.isEmpty <;> simp [empty,eq_comm]

def Present (api row : Lean.Json) := ∃ rows, api.getObjVal? "sourceSchemes" = .ok (.arr rows) ∧ row ∈ rows

theorem present (m : Interface) (row : Lean.Json) : Present m.api row ↔ Entry m row := by
  rw [←entry_iff]
  unfold Present
  simp only [emitted,Lean.Json.arr.injEq,and_assoc,exists_and_left,exists_eq_left]
  rw [←empty_iff,Array.isEmpty_iff]
  exact and_iff_right_of_imp Array.ne_empty_of_mem

def Named (api : Lean.Json) (n src : String) :=
  ∃ row, Present api row ∧ row.getObjValAs? String "name" = .ok n ∧ row.getObjValAs? String "source" = .ok src

theorem named_iff (m : Interface) (n src : String) : Named m.api n src ↔ textAt m n = some src := by
  unfold Named textAt
  simp only [present,Entry]
  constructor
  · rintro ⟨_,⟨k,t,hit,rfl⟩,key,body⟩
    rw [name,Except.ok.injEq] at key
    rw [source,Except.ok.injEq] at body
    exact Option.map_eq_some.mpr ⟨t,key ▸ hit,body⟩
  · intro h
    obtain ⟨t,hit,rfl⟩ := Option.map_eq_some.mp h
    exact ⟨_,⟨n,t,hit,rfl⟩,name ..,source ..⟩

theorem source_map {m n : Interface} (eq : m.api = n.api) : textAt m = textAt n := by
  funext key
  have same (s) : textAt m key = some s ↔ textAt n key = some s := by rw [←named_iff,←named_iff,eq]
  cases a : textAt m key <;> cases b : textAt n key <;> simp_all

/-- A body edit invalidates the logical input even if the old and
    new definitions have identical public type signatures. -/
theorem changed {m n : Interface} {k : String} (left : m.schemes[k]? = some a)
    (right : n.schemes[k]? = some b) (body : a.source ≠ b.source) : m.api ≠ n.api := by
  intro eq
  have h := congrFun (source_map eq) k
  simp [textAt,left,right,body] at h

theorem stable {m n : Interface} (same : textAt m = textAt n) (origin : m.origin = n.origin) :
    Json.field? m.api "sourceSchemes" = Json.field? n.api "sourceSchemes" := by
  rw [required_field,required_field,deterministic m n origin same]

end ViveProofs.Inference.Package.Archive
