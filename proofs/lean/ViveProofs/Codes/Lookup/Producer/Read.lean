-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Rows
import ViveProofs.CoreSyntax.Physical.Tables.Image
import ViveProofs.CoreSyntax.Ebnf.Tables.Block

/-! The rendered header and numeric row derive the Core table
    production and decode to an immutable worker containing the
    original column of the producer image. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
namespace Render
open CoreSyntax
open Vive.Source (Declaration tokens)
open Vive.Core (WordTable)
open Vive.Frontend (locatedLine)

private theorem Sound.symbol (ok : Sound c) : Header.Symbol c.name := .inl (c.named ok.name)

theorem Sound.header (ok : Sound c) : Physical.Tables.HeaderForm (Vive.Source.tokens c.header) c.name c.table.width :=
  ⟨_,.inl (c.header_tokens ok.name),.inl rfl,.inl ok.symbol⟩

theorem Sound.nonempty_row (ok : Sound c) : Vive.Source.tokens (text c.ns) ≠ [] := by
  have := List.length_pos_iff.mp ok.nonempty
  simpa [tokens_text]

theorem Sound.grammar (ok : Sound c) (r : Ebnf.Tables.Rules g) :
    Ebnf.Accepts g (.ref "storage-table")
      (Vive.Source.tokens c.header ++ ["\n"] ++ Vive.Source.tokens (text c.ns) ++ ["\n"]) := by
  have row : Ebnf.Tables.Row (Vive.Source.tokens (text c.ns)) :=
    ⟨ok.nonempty_row,fun _ m => let ⟨_,entry⟩ := ok.series.member m; Ebnf.Tables.value entry⟩
  have block : Ebnf.Tables.Block g (Vive.Source.tokens c.header) [Vive.Source.tokens (text c.ns)] :=
    ⟨r.header_iff.mpr ⟨false,_,_,_,[],c.header_tokens ok.name,ok.symbol,.inl rfl,.inl rfl⟩,by simpa⟩
  simpa [Ebnf.Tables.content,Ebnf.Tables.printed] using block.derives r

def Source (c : Column) (d : Declaration) :=
  d.header.words = Vive.Source.visibleHeader (Vive.Source.tokens c.header) ∧ ∃ row, d.body = #[row] ∧ row.words = Vive.Source.tokens (text c.ns)

theorem Sound.head (h : Sound c) (src : Source c d) :
    d.header.words = ["private","table",c.name,Physical.Tables.spelling c.table.width] := by
  rw [src.1,c.header_tokens h.name]; rfl

theorem Sound.headerForm (h : Sound c) (src : Source c d) :
    Physical.Tables.HeaderForm d.header.words c.name c.table.width d.isColumn :=
  ⟨_,.inr (h.head src),.inl rfl,.inl h.symbol⟩

theorem Sound.private_ (h : Sound c) (src : Source c d) : d.isPrivate = true := by
  rw [Declaration.isPrivate,h.head src]; rfl

theorem Sound.contents (h : Sound c) (src : Source c d) :
    Physical.Tables.Contents c.table (Physical.Tables.body path d).toList := by
  obtain ⟨_,row,one,lex⟩ := src
  have left : Physical.Tables.Row c.table.width (locatedLine path row) c.table.words.toList := by
    change Physical.Tables.Series _ row.words _
    rw [lex]
    exact h.series
  refine ⟨?_,by simpa [Column.table] using h.nonempty,by simpa [Column.table] using h.room⟩
  simpa [Physical.Tables.body,one] using Physical.Tables.Series.cons left .nil

theorem Sound.image (h : Sound c) (src : Source c d) :
    Vive.Compiler.Correspondence.Tables.image d = .ok c.table := by
  apply Physical.Tables.image_iff.mpr
  refine ⟨[c.table.words.toList],⟨c.name,_,?_,.inl rfl,?_⟩,by simp⟩
  · simp [Declaration.words,h.head src]
  · obtain ⟨_,row,one,lex⟩ := src
    rw [one]
    refine .cons ⟨?_,by simpa [Column.table] using h.room⟩ .nil
    change Physical.Tables.Series _ row.words _
    rw [lex]
    exact h.series

def Column.proc (c : Column) (path : String) (d : Declaration) :=
  WordTable.worker c.name path (locatedLine path d.header).location true c.table (d.sourceName?.getD c.name)

theorem Sound.typed (h : Sound c) (src : Source c d) :
    Physical.Tables.Typed path d (c.proc path d) := by
  refine ⟨c.name,c.table.width,h.headerForm src,c.table.words,h.contents src,?_⟩
  rw [h.private_ src]; rfl

theorem Sound.read (h : Sound c) (src : Source c d) :
    WordTable.procedure c.name path (locatedLine path d.header).location true c.table.width
      (Physical.Tables.body path d) (d.sourceName?.getD c.name) = .ok (c.proc path d) :=
  (Physical.Tables.procedure_iff _).mpr ⟨_,h.contents src,rfl⟩

theorem Sound.agrees (h : Sound c) (src : Source c d) (typed : Physical.Tables.Typed path d p) :
    p = c.proc path d := by
  obtain ⟨n,w,form,contents⟩ := typed
  obtain ⟨name,type_⟩ := form.unique (h.headerForm src)
  cases name
  cases type_
  have proc := (Physical.Tables.procedure_iff _).mpr contents
  rw [h.private_ src] at proc
  exact Except.ok.inj (proc.symm.trans (h.read src))

theorem Sound.installed (h : Sound c) (src : Source c d) (raw : d.procedure = none)
    (loaded : Vive.Frontend.declarations ms = .ok out) (unit : m ∈ ms) (mem : d ∈ m.declarations.toList) :
    c.proc (m.file.getD "") d ∈ out.program.procs := by
  obtain ⟨_,hit,typed⟩ := Physical.Tables.linked loaded unit mem raw ⟨_,.inr (h.head src)⟩
  exact h.agrees src typed ▸ hit

end Render

end ViveProofs.Codes.Lookup.Producer
