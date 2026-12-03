-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Document

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

open Vive.Source (Declaration Line)
open Vive.Core.IR (WordWidth)

theorem materialized (h : Schema d layout) (read : columns d locate = .ok fields)
    (ok : elaborate codes d locate = .ok out) :
    ∃ rows, MatrixData codes fields (d.body.toList.drop 1) rows ∧ out.toList = document d fields rows := by
  obtain ⟨_,rows,shape,unique,valid,eq⟩ := (elaborate_iff h).mp ok
  have same := (columns_iff (locate := locate) h).mpr ⟨shape,unique⟩
  cases Except.ok.inj (same.symm.trans read)
  exact ⟨rows,valid,eq⟩

theorem MatrixData.located {d : Declaration} (h : MatrixData codes fields (d.body.toList.drop 1) rows)
    (read : d.body[k+1]? = some src) :
    ∃ m, rows[k]? = some m ∧ m.source = src ∧ Valid codes fields m := by
  have link := congrArg (fun l : List Line => l[k]?) h.1
  dsimp only at link
  simp only [List.getElem?_map,List.getElem?_drop,Array.getElem?_toList,Nat.add_comm 1,read] at link
  cases found : rows[k]? with
  | none => rw [found] at link; contradiction
  | some m =>
    rw [found] at link
    exact ⟨m,rfl,Option.some.inj link,h.2 m (List.mem_of_getElem? found)⟩

private theorem actual_cell {j : Nat} (h : Valid codes fields m) (at_ : fields[j]? = some c) :
    Meaning codes c m.source.words.tail[j]! m.values[j]! := by
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
  have := h.cell bound
  rw [getElem!_pos fields j bound] at this
  exact this

private theorem width_eq (w : WordWidth) : s!"u{w.bits}" = typeName (some w) := by
  cases w <;> decide

/-- Every emitted numeric column has one table cell per data row. Its
    checked value and original source location are those of the corresponding
    field on that row. The schema occupies source index zero. -/
theorem numeric_table {c : Column} {j : Nat} (h : Schema d layout) (read : columns d locate = .ok fields)
    (ok : elaborate codes d locate = .ok out) (col : fields[j]? = some c) (typed : c.width = some w) :
    ∃ table ∈ out.toList.tail, table.header = line d.header ["table",c.name,typeName (some w)] ∧
      table.body.size = d.body.size - 1 ∧ ∀ k src, d.body[k+1]? = some src →
        ∃ n, Value codes src.words.tail[j]! n ∧ n < 2^w.bits ∧
          table.body[k]? = some (line src [toString n]) := by
  obtain ⟨rows,valid,eq⟩ := materialized h read ok
  let table : Declaration := {header := line d.header ["table",c.name,typeName (some w)],
                               body := (rows.map (·.entry j)).toArray}
  refine ⟨table,?_,rfl,?_,?_⟩
  · rw [eq,document,List.tail_cons]
    apply List.mem_filterMap.mpr
    refine ⟨(c,j),List.mem_zipIdx_iff_getElem?.mpr (by simpa using col),?_⟩
    simp only [proposedTable,Column.table,typed,width_eq,Option.map]
    rfl
  · have := congrArg List.length valid.1
    simpa [table] using this
  · intro k src at_
    obtain ⟨m,found,rfl,good⟩ := valid.located at_
    have meaning := actual_cell good col
    rw [Meaning,typed] at meaning
    obtain ⟨n,value,bound,rendered⟩ := meaning
    refine ⟨n,value,bound,?_⟩
    simp [table,Material.entry,found]
    simpa using congrArg (fun s => line m.source [s]) rendered

/-- At each byte attribute the exported lexical header stores exactly the
    decoded source bytes in hexadecimal, with its original row location. -/
theorem header_bytes {c : Column} {j : Nat} (h : Schema d layout) (read : columns d locate = .ok fields)
    (ok : elaborate codes d locate = .ok out) (col : fields[j]? = some c) (typed : c.width = none)
    (source : d.body[k+1]? = some src) :
    ∃ decl row data, out[0]? = some decl ∧ decl.body[k+1]? = some row ∧ row.number = src.number ∧
      row.words[j+1]? = some (Text.Hex.encode data) ∧ Grammar.ByteLiterals.Literal src.words.tail[j]! data := by
  obtain ⟨rows,valid,eq⟩ := materialized h read ok
  obtain ⟨m,found,rfl,good⟩ := valid.located source
  have meaning := actual_cell good col
  rw [Meaning,typed] at meaning
  obtain ⟨data,value,rendered⟩ := meaning
  let header := {d with body := (d.body[0]! :: rows.map Material.header).toArray}
  refine ⟨header,m.header,data,?_,?_,rfl,?_,value⟩
  · rw [← Array.getElem?_toList,eq]; rfl
  · simp [header,found]
  · have bound : j < m.values.length := good.size.symm ▸ (Array.getElem?_eq_some_iff.mp col).1
    change m.values[j]? = some _
    rw [List.getElem?_eq_getElem bound,← getElem!_pos m.values j bound,rendered]

private theorem names_of_tables (d : Declaration) (rows : List Material) (cols : List Column) (start : Nat) :
    cols.filterMap (fun c => c.width.map fun _ => c.name) =
      ((cols.zipIdx start).filterMap (proposedTable d rows)).map (fun t => t.header.words[1]!) := by
  induction cols generalizing start with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.zipIdx_cons,List.filterMap_cons]
    cases w : c.width <;> simp [proposedTable,Column.table,w,ih (start+1),Line.words,Vive.Source.Instruction.words]

/-- The names advertised during import preparation are exactly the numeric
    table names emitted during row elaboration, in schema order. -/
theorem advertised (h : Schema d layout) (ok : elaborate codes d locate = .ok out) :
    tables d locate = .ok (out.toList.tail.map fun t => t.header.words[1]!) := by
  obtain ⟨fields,read,_⟩ := bind_ok ok
  obtain ⟨rows,_,eq⟩ := materialized h read ok
  rw [tables,read,eq,document,List.tail_cons,←names_of_tables]
  rfl

end ViveProofs.CodeColumns
