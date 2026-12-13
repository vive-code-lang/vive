-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Capture

/-! The four tables are contiguous in the emitted source. The
    numeric table reader produces declarations in the same order
    and recovers their exact values from the original rows. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
namespace Render
open Vive.Source (Declaration)
open Vive.Source.Rows (Row)
open CoreSyntax

def columns (group : String) (xs : Array Item) := fields.map (column group · xs)

def renderedRows (cs : List Column) := cs.flatMap Column.lines

theorem emitted (xs : Array Item) (group : String) :
    (tables group xs).1.toList = renderedRows (columns group xs) := by
  simpa [columns,renderedRows,List.flatMap_map] using rendered xs group

theorem emitted_size (xs : Array Item) (group : String) : (tables group xs).1.size = 8 := by
  rw [←Array.length_toList,emitted]
  rfl

theorem field_mem (f : Field) : f ∈ fields := by cases f <;> simp [fields]

theorem column_mem (group : String) (xs : Array Item) (f : Field) : column group f xs ∈ columns group xs :=
  List.mem_map.mpr ⟨f,field_mem f,rfl⟩

inductive Captured (content : String) (file : Option String) : List Column → List Row → List Declaration → Prop where
  | done : Captured content file [] [] []
  | next (h : Span content c a b) (rest : Captured content file cs rs ds) :
      Captured content file (c::cs) (a::b::rs) (columnAt file a b :: ds)

def written (rows : List Row) := rows.map (·.slice.toString)

theorem capture {cs : List Column} {rs : List Row} (auth : ∀ r ∈ rs, File.Authored content r)
    (text_ : written rs = renderedRows cs) : ∃ ds, Captured content file cs rs ds := by
  induction cs generalizing rs with
  | nil =>
    cases rs with
    | cons _ _ => contradiction
    | nil => exact ⟨[],.done⟩
  | cons c cs ih =>
    simp only [renderedRows,List.flatMap_cons,Column.lines,List.cons_append,List.nil_append] at text_
    rcases rs with _|⟨a,_|⟨b,rest⟩⟩ <;> simp [written] at text_
    obtain ⟨hd,row,more⟩ := text_
    obtain ⟨a',b',tail⟩ : File.Authored content a ∧ File.Authored content b ∧
        ∀ r ∈ rest, File.Authored content r := by simpa using auth
    obtain ⟨ds,h⟩ := ih tail more
    exact ⟨_,.next ⟨a',b',by simp [Column.lines,hd,row]⟩ h⟩

def headers : List Row → List Row
  | hd::_::rest => hd :: headers rest
  | _ => []

def consecutive (content : String) : List Row → Prop
  | hd::row::rest => Adjacent content hd row ∧ consecutive content rest
  | [] => True
  | [_] => False

theorem Captured.read (h : Captured content file cs rows ds) (layout : consecutive content rows)
    (ok : ∀ c ∈ cs, Sound c) :
    (headers rows).mapM (readColumn file) = .ok (ds.map fun d => #[d]) := by
  induction h with
  | done => rfl
  | next here tail ih =>
    obtain ⟨valid,rest⟩ := List.forall_mem_cons.mp ok
    simp [headers,List.mapM_cons,here.read layout.1 valid,ih layout.2 rest,
      bind,Except.bind,pure,Except.pure]

theorem Captured.member (h : Captured content file cs rows ds) (mem : c ∈ cs) :
    ∃ d ∈ ds, Source c d ∧ d.procedure = none := by
  induction h with
  | done => contradiction
  | next here _ ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_,.head _,here.source,rfl⟩
    · obtain ⟨d,hit,src⟩ := ih m
      exact ⟨d,.tail _ hit,src⟩

theorem read_tables {rows : List Row} (auth : ∀ r ∈ rows, File.Authored content r)
    (head : Header.Name group) (filled : 0 < xs.size) (ok : Admissible xs) (limits : Limits xs)
    (original : written rows = (tables group xs).1.toList) (layout : consecutive content rows) :
    ∃ ds, Captured content file (columns group xs) rows ds ∧
      (headers rows).mapM (readColumn file) = .ok (ds.map fun d => #[d]) := by
  obtain ⟨ds,cap⟩ := capture (file:=file) auth (original.trans (emitted xs group))
  refine ⟨ds,cap,cap.read layout ?_⟩
  intro c mem
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp mem
  exact sound head ok filled limits f

end Render

end ViveProofs.Codes.Lookup.Producer
