-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Matrix

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

open Vive.Source (Line Declaration)

def initial (d : Declaration) (fields : Array Column) : Matrix :=
  ⟨#[d.body[0]!],Array.replicate fields.size #[]⟩

def proposedTable (d : Declaration) (rows : List Material) (field : Column × Nat) : Option Declaration :=
  field.1.table d.header d.exported (rows.map (·.entry field.2)).toArray

def document (d : Declaration) (fields : Array Column) (rows : List Material) : List Declaration :=
  {d with body := (d.body[0]! :: rows.map Material.header).toArray} ::
    fields.toList.zipIdx.filterMap (proposedTable d rows)

private theorem pushed (pairs : List (Column × Array Line)) (site : Line) (exported : Bool) (init : Array Declaration) :
    (pairs.foldl (fun result (col,rows) =>
      match col.table site exported rows with
      | none => result
      | some table => result.push table) init).toList =
    init.toList ++ pairs.filterMap (fun p => p.1.table site exported p.2) := by
  induction pairs generalizing init with
  | nil => simp
  | cons pair rest ih =>
    rcases pair with ⟨col,rows⟩
    rw [List.foldl_cons,ih,List.filterMap_cons]
    cases h : col.table site exported rows <;> simp [h]

private theorem aligned (cols : List Column) (data : List (Array Line)) (start : Nat) (d : Declaration)
    (rows : List Material) (size : cols.length = data.length)
    (contents : ∀ j, j < cols.length → cols[j]!.width.isSome →
      data[j]!.toList = rows.map (·.entry (start+j))) :
    (cols.zip data).filterMap (fun p => p.1.table d.header d.exported p.2) =
      (cols.zipIdx start).filterMap (proposedTable d rows) := by
  induction cols generalizing data start with
  | nil => simp
  | cons col cols ih =>
    cases data with
    | nil => simp at size
    | cons tab data =>
      have first : col.table d.header d.exported tab = proposedTable d rows (col,start) := by
        unfold proposedTable Column.table
        cases number : col.width with
        | none => rfl
        | some w =>
          have eq : tab.toList = rows.map (·.entry start) := contents 0 (by simp) (by simpa using number ▸ rfl)
          rw [←eq,Array.toArray_toList]
      have rest := ih data (start+1) (by simpa using size) (by
        intro j bound yes
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using contents (j+1) (by simpa using bound) yes)
      simp only [List.zip_cons_cons,List.zipIdx_cons,List.filterMap_cons,first,rest]

private theorem listed {α : Type} [Inhabited α] (xs : Array α) (j : Nat) (bound : j < xs.size) :
    xs.toList[j]! = xs[j]! := by
  rw [getElem!_pos xs.toList j bound,getElem!_pos xs j bound]
  rfl

theorem Effect.document (h : Effect fields (initial d fields) out rows) :
    (out.declarations d fields).toList = document d fields rows := by
  have head : out.rows = (d.body[0]! :: rows.map Material.header).toArray := by
    apply Array.toList_inj.mp
    simpa [initial] using h.names
  have col := aligned fields.toList out.tables.toList 0 d rows (by simpa using h.width.symm) (by
    intro j bound yes
    rw [listed _ _ bound] at yes
    rw [listed _ _ (h.width.symm ▸ bound)]
    have x := h.tables j bound yes
    have repl : (initial d fields).tables[j]! = #[] := by
      have bound' : j < (initial d fields).tables.size := by simpa [initial] using bound
      rw [getElem!_pos (initial d fields).tables j bound']
      simp [initial]
    simpa [repl] using x)
  unfold Matrix.declarations Vive.Analysis.Zipped.foldlArray
  rw [←Array.foldl_toList]
  have push := pushed (fields.zip out.tables).toList d.header d.exported #[{d with body := out.rows}]
  refine push.trans ?_
  rw [Array.toList_zip,col,head]
  rfl

private theorem bodyFold (d : Declaration) (fields : Array Column) (init : Matrix) :
    d.body.foldlM (Matrix.append codes fields locate) init (start := 1) =
    (d.body.toList.drop 1).foldlM (Matrix.append codes fields locate) init := by
  have tail : (d.body.extract 1 d.body.size).toList = d.body.toList.drop 1 := by
    rw [Array.toList_extract,List.extract]
    apply List.take_of_length_le
    simp
  rw [Array.foldlM_start_stop,←Array.foldlM_toList,tail]

private theorem compiled (h : Schema d layout) (read : columns d locate = .ok fields) :
    elaborate codes d locate = (do
      let data ← (d.body.toList.drop 1).foldlM (Matrix.append codes fields locate) (initial d fields)
      return data.declarations d fields) := by
  simp only [elaborate,read,columns_present h read,Bool.false_eq_true,↓reduceIte,bind,Except.bind]
  rw [bodyFold]
  rfl

/-- A header with attributes elaborates iff the schema is valid and unique,
    every row has the declared number of cells, and each cell has the
    corresponding meaning. The first declaration is the normalized header.
    Numeric tables follow in column order with entries in original row order. -/
theorem elaborate_iff (h : Schema d layout) :
    elaborate codes d locate = .ok out ↔ ∃ fields rows,
      Shape d.header.words[1]! layout fields.toList ∧ (fields.toList.map Column.name).Nodup ∧
      MatrixData codes fields (d.body.toList.drop 1) rows ∧ out.toList = document d fields rows := by
  have width (fields : Array Column) : (initial d fields).tables.size = fields.size := by simp [initial]
  constructor
  · intro ok
    obtain ⟨fields,read,_⟩ := bind_ok ok
    obtain ⟨shape,unique⟩ := (columns_iff h).mp read
    rw [compiled h read] at ok
    obtain ⟨m,loaded,last⟩ := bind_ok ok
    obtain ⟨rows,meaning,effect⟩ := matrix_sound _ (width fields) loaded
    cases last
    exact ⟨fields,rows,shape,unique,meaning,effect.document⟩
  · rintro ⟨fields,rows,shape,unique,meaning,eq⟩
    have read : columns d locate = .ok fields := (columns_iff h).mpr ⟨shape,unique⟩
    obtain ⟨_,pass,built⟩ := matrix_complete (locate := locate) (width fields) meaning
    rw [compiled h read,pass]
    exact congrArg Except.ok (Array.toList_inj.mp (built.document.trans eq.symm))

theorem no_schema (none_ : schema? d = none) : elaborate codes d locate = .ok #[d] := by
  simp [elaborate,columns,none_,pure,Except.pure,bind,Except.bind]

end ViveProofs.CodeColumns
