-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Collections

namespace ViveProofs.Imports
open Vive.Source
open Vive.Surface.Frame (Codes CodeGroup)
open Std

variable (names : FileNames) (index : Thunk Codes) (only : Bool)

/-- A skipped local member belongs to the declaration prefix. Otherwise
    the caller consults exactly one canonical identity. -/
theorem catalog (name : String) :
    (names.catalog index only).group? name =
      if only && names.own.codes.contains name then none else
        names.codes[name]?.bind index.get.group? := by
  unfold FileNames.catalog Vive.Surface.Frame.Codes.group?
  dsimp only
  by_cases empty : names.codes.isEmpty
  · have missing : names.codes.contains name = false := HashMap.contains_of_isEmpty empty
    rw [HashMap.contains_eq_isSome_getElem?] at missing
    have absent : names.codes[name]? = none := by cases hit : names.codes[name]? <;> simp_all
    simp [empty,absent]
  · simp [empty]

theorem visible_iff :
    (names.catalog index only).group? name = some g ↔
      (only = false ∨ !names.own.codes.contains name) ∧
        ∃ id, names.codes[name]? = some id ∧ index.get.group? id = some g := by
  rw [catalog]
  cases only <;> cases h : names.own.codes.contains name <;> cases names.codes[name]? <;> simp

theorem rows (name : String) :
    (names.catalog index only).namedRows? name =
      if only && names.own.tables.contains name then none else
        names.tables[name]?.bind index.get.namedRows? := by
  simp [FileNames.catalog,Vive.Surface.Frame.Codes.namedRows?,Vive.Surface.Frame.NamedRows.merge?] <;> rfl

/-- Growth outside the selected identity cannot change a lookup. -/
theorem stable (other : Thunk Codes)
    (same : ∀ id, names.codes[name]? = some id → other.get.group? id = index.get.group? id) :
    (names.catalog other only).group? name = (names.catalog index only).group? name := by
  rw [catalog,catalog]
  cases chosen : names.codes[name]? with
  | none => rfl
  | some id => simp [same id chosen]

end ViveProofs.Imports
