-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Column

import Vive.Core.Check.Names

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

open Vive.Source (Declaration Line)

inductive Shape (family : String) : List String → List Column → Prop
  | nil : Shape family [] []
  | field (ok : Field family f c) (next : Shape family fs cs) : Shape family (f::fs) (c::cs)

theorem Shape.length (h : Shape name fs cs) : fs.length = cs.length := by
  induction h <;> simp_all

private def readList (family : String) (site : Line) (fields : List String) (acc : Array Column) :
    Except String (Array Column) := do
  let mut result := acc
  for field in fields do result := result.push (← Column.read family site field)
  return result

private theorem cons : readList family site (field::rest) acc = (do
    let c ← Column.read family site field
    readList family site rest (acc.push c)) := by
  simp [readList]

private theorem readList_iff (fs : List String) (cs : Array Column) :
    readList family site fs acc = .ok cs ↔ ∃ xs, Shape family fs xs ∧ cs.toList = acc.toList ++ xs := by
  induction fs generalizing acc with
  | nil =>
    constructor
    · intro ok
      have eq : acc = cs := Except.ok.inj ok
      exact ⟨[],.nil,by simp [eq]⟩
    · rintro ⟨_,shape,eq⟩
      cases shape
      have same : cs = acc := by simpa using eq
      rw [same]
      rfl
  | cons f fs ih =>
    rw [cons]
    constructor
    · intro ok
      obtain ⟨_,read,tail⟩ := bind_ok ok
      obtain ⟨xs,shape,eq⟩ := ih.mp tail
      exact ⟨_::xs,.field ((field_iff ..).mp read) shape,by simpa using eq⟩
    · rintro ⟨xs,shape,eq⟩
      cases shape with
      | field valid next =>
        rw [(field_iff (site := site) ..).mpr valid]
        exact ih.mpr ⟨_,next,by simpa using eq⟩

private def distinct (site : Line) (cs : Array Column) : Except String (Array Column) := do
  unless Vive.allDistinct (cs.toList.map Column.name) do invalidCodeRow site "duplicate code column"
  return cs

private theorem distinct_iff : distinct site cs = .ok out ↔ (cs.toList.map Column.name).Nodup ∧ cs = out := by
  rw [← Vive.allDistinct_iff]
  unfold distinct
  cases Vive.allDistinct (cs.toList.map Column.name) <;> simp [invalidCodeRow,Vive.Surface.failAt,bind,Except.bind,pure,Except.pure]

theorem columns_iff (h : Schema d fields) :
    columns d locate = .ok cs ↔ Shape d.header.words[1]! fields cs.toList ∧ (cs.toList.map Column.name).Nodup := by
  have read := (schema_iff d).mpr h
  let site := locate d.body[0]!
  let family := d.header.words[1]!
  have binds : columns d locate = (do
      let cols ← readList family site fields #[]
      distinct site cols) := by
    rw [columns,read]
    simp only [readList,bind_pure]
    rfl
  rw [binds]
  constructor
  · intro ok
    obtain ⟨_,loaded,done⟩ := bind_ok ok
    obtain ⟨unique,rfl⟩ := distinct_iff.mp done
    obtain ⟨_,shape,eq⟩ := (readList_iff ..).mp loaded
    rw [eq]
    rw [eq] at unique
    exact ⟨shape,unique⟩
  · rintro ⟨shape,unique⟩
    rw [(readList_iff (site := site) (family := family) (acc := #[]) fields cs).mpr ⟨_,shape,rfl⟩]
    exact distinct_iff.mpr ⟨unique,rfl⟩

theorem columns_present (h : Schema d fields) (ok : columns d locate = .ok cs) : cs.isEmpty = false := by
  obtain ⟨shape,_⟩ := (columns_iff h).mp ok
  obtain ⟨_,_,_,_,any⟩ := h
  have size := shape.length
  have filled : fields ≠ [] := by intro empty; rw [empty] at any; contradiction
  simpa [Array.isEmpty,← Array.length_toList,← size] using filled

end ViveProofs.CodeColumns
