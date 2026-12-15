-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Matrix

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

open Vive.Source (Line Declaration)

def proposedTable (d : Declaration) (rows : List Material) (field : Column × Nat) : Option Declaration :=
  field.1.width.map fun w => field.1.table d.header d.exported w (rows.map (·.entry field.2)).toArray

def document (d : Declaration) (fields : Array Column) (rows : List Material) : List Declaration :=
  {d with body := (d.body[0]! :: rows.map Material.header).toArray} ::
    fields.toList.zipIdx.filterMap (proposedTable d rows)

private theorem emitted {rows : Array Row} (same : rows.toList = ms.map Material.row) :
    (declarations d fields rows).toList = document d fields ms := by
  have body : rows.foldl (fun out row => out.push row.header) ((Array.mkEmpty d.body.size).push d.body[0]!) =
      (d.body[0]! :: ms.map Material.header).toArray := by
    apply Array.toList_inj.mp
    rw [←Array.foldl_toList,←List.foldl_map (f := Row.header) (g := Array.push),List.foldl_push]
    simp [same,List.map_map,Function.comp_def,Material.row,Array.mkEmpty,Array.emptyWithCapacity]
  have cells (j : Nat) : rows.map (fun row => {row.header with content := .text [row.values[j]!]}) =
      (ms.map (·.entry j)).toArray := by
    apply Array.toList_inj.mp
    simp [same,List.map_map,Function.comp_def,Material.row,Material.header,Material.entry,line]
  simp [declarations,document,body,cells]
  rfl

private theorem compiled (h : Schema d layout) (read : columns d locate = .ok fields) :
    elaborate codes d locate = (do
      let data ← (d.body.toList.drop 1).foldlM (Row.read codes fields.toList fields.size locate) #[]
      return declarations d fields data) := by
  simp only [elaborate,read,columns_present h read,Bool.false_eq_true,↓reduceIte,bind,Except.bind]
  rw [Lists.foldlM_drop]
  rfl

/-- A header with attributes elaborates iff the schema is valid and unique,
    every row has the declared number of cells, and each cell has the
    corresponding meaning. The first declaration is the normalized header.
    Numeric tables follow in column order with entries in original row order. -/
theorem elaborate_iff (h : Schema d layout) :
    elaborate codes d locate = .ok out ↔ ∃ fields rows,
      Shape d.header.words[1]! layout fields.toList ∧ (fields.toList.map Column.name).Nodup ∧
      MatrixData codes fields (d.body.toList.drop 1) rows ∧ out.toList = document d fields rows := by
  constructor
  · intro ok
    obtain ⟨fields,read,_⟩ := bind_ok ok
    obtain ⟨shape,unique⟩ := (columns_iff h).mp read
    rw [compiled h read] at ok
    obtain ⟨_,loaded,last⟩ := bind_ok ok
    obtain ⟨rows,meaning,same⟩ := (matrix_iff ..).mp loaded
    cases last
    exact ⟨fields,rows,shape,unique,meaning,emitted same⟩
  · rintro ⟨fields,rows,shape,unique,meaning,eq⟩
    have read : columns d locate = .ok fields := (columns_iff h).mpr ⟨shape,unique⟩
    let data := (rows.map Material.row).toArray
    have pass : (d.body.toList.drop 1).foldlM (Row.read codes fields.toList fields.size locate) #[] = .ok data :=
      (matrix_iff ..).mpr ⟨rows,meaning,by simp [data]⟩
    rw [compiled h read,pass]
    exact congrArg Except.ok (Array.toList_inj.mp ((emitted (by simp [data])).trans eq.symm))

theorem no_schema (none_ : schema? d = none) : elaborate codes d locate = .ok #[d] := by
  simp [elaborate,columns,none_,pure,Except.pure,bind,Except.bind]

end ViveProofs.CodeColumns
