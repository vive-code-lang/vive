-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Read
import ViveProofs.CoreSyntax.File.Procedure

/-! The three physical rows for one column open a private table,
    supply one numeric row and close it. The declaration is appended
    in the original lexical scope, with its exact source locations. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
namespace Render
open Vive.Source (Line Declaration)
open Vive.Source.Blocks (State instruction finishBlock)
open Vive.Source.Rows (Row)
open Vive.Surface.Frame (TypeNames RecordShapes)
open CoreSyntax

def declared (hd row : Line) : Declaration := {header := hd,body := #[row]}

private theorem name_id {hd : Line} (types : TypeNames) (ws : hd.words = ["private","table",name,wd]) :
    types.declaration (File.header hd) = File.header hd := by
  have no : TypeNames.declared? (File.header hd) = none := by
    simp [TypeNames.declared?,File.header,ws,Vive.Source.recordModifiers,guard]
  unfold TypeNames.declaration
  unfold File.header at no
  simp [no,ws,File.header,Id.run]

private theorem start {hd : Line} (s : State) (closed : s.current = none)
    (ws : hd.words = ["private","table",name,wd]) :
    s.add types hd = .ok {s with current := some (File.header hd)} := by
  have same := name_id types ws
  change types.declaration {header:=hd} = {header:=hd} at same
  have shape : s.shapes.declare {header := hd} = s.shapes := by
    change s.shapes.add ({header := hd} : Declaration).words = s.shapes
    simp only [Declaration.words,ws]
    rfl
  simp [State.add,State.header,ws,closed,same,Declaration.words,shape,File.header,pure,Except.pure,bind,Except.bind]

private theorem not_end (ns : List Nat) : Vive.Source.tokens (text ns) ≠ ["end"] := by
  rw [tokens_text]
  intro same
  have bad : "end" ∈ ns.map toString := by rw [same]; simp
  obtain ⟨n,_,eq⟩ := List.mem_map.mp bad
  have x := (Wire.Numeral.rendered n).digits 'e' (by rw [eq]; decide)
  rw [show 'e'.isDigit = false by decide] at x
  contradiction

private theorem payload {row : Line} (s : State) (head : s.current = some (File.header hd))
    (ok : Sound c) (src : row.words = Vive.Source.tokens (text c.ns)) :
    s.add types row = .ok {s with current := some (declared hd row)} := by
  simp [State.add,head,src,ok.nonempty_row,not_end,declared,File.header,pure,Except.pure,bind,Except.bind]

private theorem end_column {line : Line} (s : State) (current : s.current = some (declared hd row))
    (ws : hd.words = ["private","table",name,wd]) (mark : line.words = ["end"]) :
    s.add types line = .ok ({s with current:=none}.publish (declared hd row)) := by
  have unmodified : types.coreBody (declared hd row) = declared hd row := by
    simp [declared,TypeNames.coreBody,Id.run]
  have raw : Vive.Source.TableOffsets.arguments (declared hd row) = ["table",name,wd] := by
    simp [Vive.Source.TableOffsets.arguments,declared,ws]
  simp [State.add,current,mark,unmodified,finishBlock,raw,State.publish,pure,Except.pure,bind,Except.bind]

private theorem scan {r : Row} (h : File.Authored content r)
    (ok : ∃ d, current = some d ∧ d.words.head? = some "table") :
    instruction current file r = File.lineAt file r := by
  apply (File.line_iff h).mpr
  refine ⟨File.written r,?_,rfl⟩
  obtain ⟨d,rfl,head⟩ := ok
  simp [File.Words,File.ordinary,head]
  exact (CoreSyntax.Unicode.tokens_iff _).mp rfl

def columnAt (file : Option String) (hd row : Row) := declared (File.headerAt file hd) (File.lineAt file row)

structure Span (content : String) (c : Column) (hd row last : Row) : Prop where
  firstRow : File.Authored content hd
  payloadRow : File.Authored content row
  finalRow : File.Authored content last
  text : [hd.slice.toString,row.slice.toString,last.slice.toString] = c.lines

theorem Span.source (h : Span content c hd row last) : Source c (columnAt file hd row) := by
  obtain ⟨head,body,_⟩ : hd.slice.toString = c.header ∧ row.slice.toString = Render.text c.ns ∧ last.slice.toString = "end" := by
    simpa [Column.lines] using h.text
  exact ⟨congrArg (Vive.Source.visibleHeader ∘ Vive.Source.tokens) head,_,rfl,congrArg Vive.Source.tokens body⟩

theorem Span.read (h : Span content c hd row last) (v : Sound c) (s : State) (closed : s.current = none) :
    ([hd,row,last].foldlM (fun state line => state.read types file line) s) = .ok (s.publish (columnAt file hd row)) := by
  let l := File.headerAt file hd
  let b := File.lineAt file row
  let z := File.lineAt file last
  obtain ⟨header_,body_,end_⟩ : hd.slice.toString = c.header ∧ row.slice.toString = Render.text c.ns ∧ last.slice.toString = "end" := by
    simpa [Column.lines] using h.text
  have open_ : l.words = ["private","table",c.name,CoreSyntax.Physical.Tables.spelling c.table.width] :=
    v.head (h.source (file:=file))
  have row_ : b.words = Vive.Source.tokens (Render.text c.ns) := congrArg Vive.Source.tokens body_
  have last_ : z.words = ["end"] := (congrArg Vive.Source.tokens end_).trans end_tokens
  let a := {s with current := some (File.header l)}
  let t := {s with current := some (declared l b)}
  have one : s.read types file hd = .ok a := by
    have header : instruction none file hd = l := (File.line_iff h.firstRow).mpr
      ⟨_,⟨File.written hd,(CoreSyntax.Unicode.tokens_iff _).mp rfl,rfl⟩,rfl⟩
    have first : hd.slice.front = 't' := by
      obtain ⟨_,written⟩ := h.firstRow.spelling
      rw [←h.firstRow.window]
      rw [header_] at written ⊢
      exact written.front_window
    rw [State.read,closed,header,first]
    exact start s closed open_
  have head : (File.header l).words.head? = some "table" := by simp [Declaration.words,File.header,open_]
  have two : a.read types file row = .ok t := by
    rw [State.read,scan h.payloadRow ⟨_,rfl,head⟩]
    exact payload a rfl v row_
  have same : {t with current := none} = s := by cases s; cases closed; rfl
  have three : t.read types file last = .ok (s.publish (columnAt file hd row)) := by
    rw [State.read,scan h.finalRow ⟨declared l b,rfl,head⟩]
    change t.add types z = _
    rw [end_column t rfl open_ last_,same]
    rfl
  simp only [List.foldlM_cons,List.foldlM_nil,one,two,three,bind,Except.bind]
  rfl

end Render

end ViveProofs.Codes.Lookup.Producer
