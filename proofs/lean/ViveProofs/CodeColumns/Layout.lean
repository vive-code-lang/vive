-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Column

import Vive.Core.Check.Names
import Vive.Core.Result.Lists

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns

inductive Shape (family : String) : List String → List Column → Prop
  | nil : Shape family [] []
  | field (ok : Field family f c) (next : Shape family fs cs) : Shape family (f::fs) (c::cs)

theorem Shape.length (h : Shape name fs cs) : fs.length = cs.length := by
  induction h <;> simp_all

private theorem readList_iff (fs : List String) (cs : List Column) :
    fs.mapM (fun f => Column.read family site f) = .ok cs ↔ Shape family fs cs := by
  rw [Vive.Core.Result.mapM_ok_iff]
  induction fs generalizing cs <;> cases cs
  case nil.nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  case cons.cons f fs ih c cs =>
    simp only [List.map_cons,List.cons.injEq,field_iff,ih]
    constructor
    · rintro ⟨one,rest⟩; exact .field one rest
    · intro ok; cases ok with | field one rest => exact ⟨one,rest⟩
  all_goals constructor <;> intro h <;> cases h

theorem columns_iff (h : Schema d fields) :
    columns d locate = .ok cs ↔ Shape d.header.words[1]! fields cs.toList ∧ (cs.toList.map Column.name).Nodup := by
  rw [columns,(schema_iff d).mpr h]
  simp only [← readList_iff (site := locate d.body[0]!),← Vive.allDistinct_iff]
  unfold readColumns
  cases read : fields.mapM (fun f => Column.read d.header.words[1]! (locate d.body[0]!) f) with
  | error e => simp [read,bind,Except.bind]
  | ok xs =>
    cases cs
    cases ok : Vive.allDistinct (xs.map Column.name) <;>
      simp_all [invalidCodeRow,Vive.Surface.failAt,bind,Except.bind,pure,Except.pure]
    all_goals rintro rfl; exact ok

theorem columns_present (h : Schema d fields) (ok : columns d locate = .ok cs) : cs.isEmpty = false := by
  obtain ⟨shape,_⟩ := (columns_iff h).mp ok
  obtain ⟨_,_,_,_,any⟩ := h
  have size := shape.length
  have filled : fields ≠ [] := by intro empty; rw [empty] at any; contradiction
  simpa [Array.isEmpty,← Array.length_toList,← size] using filled

end ViveProofs.CodeColumns
