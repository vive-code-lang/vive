-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Read
import ViveProofs.CoreSyntax.File.Procedure
import Vive.Source.NumericTables

/-! A generated column contains a private table header and a single
    indented row. The production reader stops before the next declaration. -/
namespace ViveProofs.Codes.Lookup.Producer.Render
open Vive.Source (Line Declaration)
open Vive.Source.Rows (Row)
open CoreSyntax

def columnAt (file : Option String) (hd row : Row) : Declaration :=
  {header := File.headerAt file hd,body := #[File.lineAt file row]}

structure Span (content : String) (c : Column) (hd row : Row) : Prop where
  firstRow : File.Authored content hd
  payloadRow : File.Authored content row
  text : [hd.slice.toString,row.slice.toString] = c.lines

theorem Span.source (h : Span content c hd row) : Source c (columnAt file hd row) := by
  obtain ⟨head,body⟩ : hd.slice.toString = c.header ∧ row.slice.toString = Render.text c.ns := by
    simpa [Column.lines] using h.text
  exact ⟨congrArg (Vive.Source.visibleHeader ∘ Vive.Source.tokens) head,_,rfl,congrArg Vive.Source.tokens body⟩

structure Adjacent (content : String) (hd row : Row) : Prop where
  inside : hd.after.byte < content.utf8ByteSize
  cell : hd.after.row content = row
  dedent : row.after.byte < content.utf8ByteSize → Vive.Source.Rows.topLevel (row.after.row content).slice

def readColumn (file : Option String) (hd : Row) : Except String (Array Declaration) := do
  let d ← Vive.Source.NumericTables.header hd (File.headerAt file hd)
  Vive.Source.NumericTables.read hd d

private theorem Span.payload (h : Span content c hd row) (a : Adjacent content hd row) (ok : Sound c) :
    Vive.Source.Headers.codeBody content hd.after {header:=File.headerAt file hd} true =
      .ok (row.after,columnAt file hd row) := by
  have body : row.slice.toString = Render.text c.ns := by
    exact (List.cons.inj (List.cons.inj h.text).2).1
  have front : row.slice.front = ' ' := by
    obtain ⟨_,written⟩ := h.payloadRow.spelling
    rw [←h.payloadRow.window]
    rw [body] at written ⊢
    exact written.front_window
  have words : Vive.Source.lineTokens row.slice = File.written row :=
    (h.payloadRow.words _).mpr ((Unicode.tokens_iff _).mp rfl)
  have nonempty : (File.written row).isEmpty = false := by
    simp [File.written,body,ok.nonempty_row]
  have indented : Vive.Source.codeBoundary true row.slice = false := by
    simp [Vive.Source.codeBoundary,Vive.Source.Rows.topLevel,front]
  rw [Vive.Source.Headers.codeBody,dif_pos a.inside,a.cell]
  simp only [indented,words,nonempty,Bool.false_eq_true,↓reduceIte]
  change Vive.Source.Headers.codeBody content row.after (columnAt file hd row) true = _
  rw [Vive.Source.Headers.codeBody]
  by_cases more : row.after.byte < content.utf8ByteSize
  · simp [more,Vive.Source.codeBoundary,a.dedent more,pure,Except.pure]
  · simp [more,pure,Except.pure]

theorem Span.read (h : Span content c hd row) (a : Adjacent content hd row) (ok : Sound c) :
    readColumn file hd = .ok #[columnAt file hd row] := by
  let l := File.headerAt file hd
  have head : l.words = ["private","table",c.name,Physical.Tables.spelling c.table.width] :=
    ok.head (h.source (file:=file))
  have start : Vive.Source.NumericTables.header hd l = .ok {header:=l} := by
    simp [Vive.Source.NumericTables.header,Declaration.words,head,pure,Except.pure]
  have body : Vive.Source.NumericTables.authored hd {header:=l} = .ok (columnAt file hd row) := by
    simp [Vive.Source.NumericTables.authored,h.firstRow.source,h.payload a ok,l,bind,Except.bind,pure,Except.pure]
  have args : Vive.Source.TableOffsets.arguments (columnAt file hd row) =
      ["table",c.name,Physical.Tables.spelling c.table.width] := by
    simp [Vive.Source.TableOffsets.arguments,columnAt,show (File.headerAt file hd).words = _ from head]
  have plain : Vive.Source.NumericTables.starts (columnAt file hd row).words = false := by
    simp only [Declaration.words,columnAt,show (File.headerAt file hd).words = _ from head]
    cases c.table.width <;> rfl
  change (Vive.Source.NumericTables.header hd l >>= Vive.Source.NumericTables.read hd) = _
  simp [start,Vive.Source.NumericTables.read,body,plain,Vive.Source.Blocks.finishBlock,args,
    bind,Except.bind,pure,Except.pure]

end ViveProofs.Codes.Lookup.Producer.Render
