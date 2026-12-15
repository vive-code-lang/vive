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

private theorem width_eq (w : WordWidth) : s!"u{w.bits}" = typeName (.unsigned w) := by
  cases w <;> decide

def tableWords (exported : Bool) (words : List String) :=
  if exported then words else "private" :: words

/-- Every emitted numeric column has one table cell per data row. Its
    checked value and original source location are those of the corresponding
    field on that row. The schema occupies source index zero. -/
theorem stored_table {c : Column} {j : Nat} (h : Schema d layout) (read : columns d locate = .ok fields)
    (ok : elaborate codes d locate = .ok out) (col : fields[j]? = some c) (typed : c.width = some w) :
    ∃ table ∈ out.toList.tail, table.header = line d.header (tableWords d.exported ["table",c.name,typeName (.unsigned w)]) ∧
      table.body.size = d.body.size - 1 ∧ ∀ k src, d.body[k+1]? = some src →
        ∃ text, Meaning codes c src.words.tail[j]! text ∧ table.body[k]? = some (line src [text]) := by
  obtain ⟨rows,valid,eq⟩ := materialized h read ok
  let table : Declaration := {header := line d.header (tableWords d.exported ["table",c.name,typeName (.unsigned w)]),
                               body := (rows.map (·.entry j)).toArray,
                               tableType? := some (.column (match c.encoding with
                                 | .floating p => p.spelling
                                 | _ => typeName (.unsigned w)))}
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
    exact ⟨_,actual_cell good col,by simp [table,Material.entry,found]⟩

theorem numeric_table {c : Column} {j : Nat} (h : Schema d layout) (read : columns d locate = .ok fields)
    (ok : elaborate codes d locate = .ok out) (col : fields[j]? = some c) (typed : c.encoding = .unsigned w) :
    ∃ table ∈ out.toList.tail, table.header = line d.header (tableWords d.exported ["table",c.name,typeName (.unsigned w)]) ∧
      table.body.size = d.body.size - 1 ∧ ∀ k src, d.body[k+1]? = some src →
        ∃ n, Unsigned codes w src.words.tail[j]! n ∧ n < 2^w.bits ∧
          table.body[k]? = some (line src [toString n]) := by
  obtain ⟨table,mem,head,size,entries⟩ := stored_table (w := w) h read ok col (by simp [Column.width,typed])
  refine ⟨table,mem,head,size,fun k src idx => ?_⟩
  obtain ⟨_,meaning,entry⟩ := entries k src idx
  rw [Meaning,typed] at meaning
  obtain ⟨n,val,fit,rfl⟩ := meaning
  exact ⟨n,val,fit,entry⟩

def carrier : Vive.IEEE.Precision → WordWidth
  | .binary32 => .u32
  | .binary64 => .u64

/-- A floating attribute stores the bits of its original complete decimal at
    the schema precision, including its sign, in the word table at that row. -/
theorem floating_table {c : Column} {j : Nat} (h : Schema d layout) (read : columns d locate = .ok fields)
    (ok : elaborate codes d locate = .ok out) (col : fields[j]? = some c) (typed : c.encoding = .floating p) :
    ∃ table ∈ out.toList.tail, table.header = line d.header (tableWords d.exported ["table",c.name,typeName (.unsigned (carrier p))]) ∧
      table.body.size = d.body.size - 1 ∧ ∀ k src, d.body[k+1]? = some src →
        Literal src.words.tail[j]! ∧ table.body[k]? = some (line src [toString (encoded p src.words.tail[j]!).toNat]) := by
  have width : c.width = some (carrier p) := by cases p <;> simp [Column.width,typed,carrier]
  obtain ⟨table,mem,head,size,entries⟩ := stored_table h read ok col width
  refine ⟨table,mem,head,size,fun k src idx => ?_⟩
  obtain ⟨_,meaning,entry⟩ := entries k src idx
  rw [Meaning,typed] at meaning
  obtain ⟨decimal,rfl⟩ := meaning
  exact ⟨decimal,entry⟩

/-- At each byte attribute the exported lexical header stores exactly the
    decoded source bytes in hexadecimal, with its original row location. -/
theorem header_bytes {c : Column} {j : Nat} (h : Schema d layout) (read : columns d locate = .ok fields)
    (ok : elaborate codes d locate = .ok out) (col : fields[j]? = some c) (typed : c.encoding = .bytes)
    (source : d.body[k+1]? = some src) :
    ∃ decl row data, out[0]? = some decl ∧ decl.body[k+1]? = some row ∧ row.number = src.number ∧
      row.words[j+1]? = some (Text.Hex.encode data) ∧ Grammar.ByteCells.Literal src.words.tail[j]! data := by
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
      ((cols.zipIdx start).filterMap (proposedTable d rows)).map (fun t => t.words[1]!) := by
  induction cols generalizing start with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.zipIdx_cons,List.filterMap_cons]
    cases w : c.width <;> cases e : d.exported <;>
      simp [proposedTable,Column.table,w,e,ih (start+1),Declaration.words,Line.words,Vive.Source.Instruction.words]

def kind (c : Column) : TableKind := match c.encoding with
  | .floating p => .floating p
  | _ => .word

def offered (family : String) (c : Column) : Option (String × TableKind) :=
  c.width.map fun _ => (family ++ "::" ++ c.field,kind c)

theorem offerings (read : columns d locate = .ok fields) :
    tables d locate = .ok (fields.toList.filterMap (offered d.header.words[1]!)) := by
  rw [tables,read]
  have one (family : String) (c : Column) :
      c.numericTable?.map (fun (_,k) => (family ++ "::" ++ c.field,k)) = offered family c := by
    cases w : c.width <;> simp [Column.numericTable?,w,offered,kind]; rfl
  rcases fields with ⟨_ | ⟨c,cs⟩⟩
  · rfl
  · simp [bind,Except.bind,one,pure,Except.pure]

private theorem names (h : Shape family schema fields) :
    ∃ labels : List String,
      (fields.filterMap (offered family)).map Prod.fst = labels.map (family ++ "::" ++ ·) ∧
      fields.filterMap (fun c => c.width.map (fun _ => c.name)) = labels.map (family ++ "." ++ ·) := by
  induction h with
  | nil => exact ⟨[],rfl,rfl⟩
  | @field f c fs cs ok rest ih =>
    obtain ⟨labels,source,physical⟩ := ih
    obtain ⟨key,_,_,_,_,eq⟩ := ok
    obtain ⟨id,label⟩ := Prod.mk.inj eq
    cases w : c.width with
    | none => exact ⟨labels,by simp [offered,w,source],by simp [w,physical]⟩
    | some _ => exact ⟨key :: labels,by simp [offered,w,label,source],by simp [w,id,physical]⟩

/-- Each explicit selector and its physical worker name share one owner
    and one field label. Both lists follow the numeric schema order. -/
theorem advertised (h : Schema d layout) (ok : elaborate codes d locate = .ok out) :
    ∃ labels : List String,
      (tables d locate).map (List.map Prod.fst) = .ok (labels.map (d.header.words[1]! ++ "::" ++ ·)) ∧
      out.toList.tail.map (fun t => t.words[1]!) = labels.map (d.header.words[1]! ++ "." ++ ·) := by
  obtain ⟨fields,read,_⟩ := bind_ok ok
  obtain ⟨rows,_,eq⟩ := materialized h read ok
  obtain ⟨labels,src,ids⟩ := names ((columns_iff h).mp read).1
  rw [offerings read,eq,document,List.tail_cons,←names_of_tables]
  exact ⟨labels,congrArg Except.ok src,ids⟩

end ViveProofs.CodeColumns
