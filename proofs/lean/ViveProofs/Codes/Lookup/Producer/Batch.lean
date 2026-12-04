-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Capture

/-! The four tables are contiguous in the emitted source. The
    physical reader appends their declarations in the same order
    and recovers their exact values from the original rows. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
namespace Render
open Vive.Source (Declaration)
open Vive.Source.Blocks (State)
open Vive.Source.Rows (Row)
open CoreSyntax

def columns (group : String) (xs : Array Item) := fields.map (column group · xs)

def renderedRows (cs : List Column) := cs.flatMap Column.lines

theorem emitted (xs : Array Item) (group : String) :
    (tables group xs).1.toList = renderedRows (columns group xs) := by
  simpa [columns,renderedRows,List.flatMap_map] using rendered xs group

theorem emitted_size (xs : Array Item) (group : String) : (tables group xs).1.size = 12 := by
  rw [←Array.length_toList,emitted]
  rfl

theorem field_mem (f : Field) : f ∈ fields := by cases f <;> simp [fields]

theorem column_mem (group : String) (xs : Array Item) (f : Field) : column group f xs ∈ columns group xs :=
  List.mem_map.mpr ⟨f,field_mem f,rfl⟩

inductive Captured (content : String) (file : Option String) : List Column → List Row → List Declaration → Prop where
  | done : Captured content file [] [] []
  | next (h : Span content c a b z) (rest : Captured content file cs rs ds) :
      Captured content file (c::cs) (a::b::z::rs) (columnAt file a b :: ds)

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
    rcases rs with _|⟨a,_|⟨b,_|⟨z,rest⟩⟩⟩ <;> simp [written] at text_
    obtain ⟨hd,row,last,more⟩ := text_
    obtain ⟨a',b',z',tail⟩ : File.Authored content a ∧ File.Authored content b ∧ File.Authored content z ∧
        ∀ r ∈ rest, File.Authored content r := by simpa using auth
    obtain ⟨ds,h⟩ := ih tail more
    exact ⟨_,.next ⟨a',b',z',by simp [Column.lines,hd,row,last]⟩ h⟩

def append (s : State) (ds : List Declaration) := {s with result.declarations := s.result.declarations ++ ds.toArray}

private theorem append_nil (s : State) : append s [] = s := by simp [append]

private theorem append_cons (s : State) : append (s.publish d) ds = append s (d::ds) := by
  have same : (s.result.declarations.push d) ++ ds.toArray = s.result.declarations ++ (d::ds).toArray := by
    apply Array.toList_inj.mp
    simp
  simp only [append,State.publish,same]

theorem Captured.read (h : Captured content file cs rows ds) (ok : ∀ c ∈ cs, Sound c)
    (s : State) (closed : s.current = none) :
    rows.foldlM (fun state line => state.read types file line) s = .ok (append s ds) := by
  induction h generalizing s with
  | done => rw [append_nil]; rfl
  | @next c a b z cs rs ds here tail ih =>
    obtain ⟨valid,rest⟩ := List.forall_mem_cons.mp ok
    let next := s.publish (columnAt file a b)
    have first := here.read (types:=types) (file:=file) valid s closed
    have later := ih rest next closed
    rw [show a::b::z::rs = [a,b,z] ++ rs from rfl,List.foldlM_append,first]
    change rs.foldlM _ next = _
    rw [later,append_cons]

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
    (original : written rows = (tables group xs).1.toList) (s : State) (closed : s.current = none) :
    ∃ ds, Captured content file (columns group xs) rows ds ∧
      rows.foldlM (fun state line => state.read types file line) s = .ok (append s ds) := by
  obtain ⟨ds,cap⟩ := capture (file:=file) auth (original.trans (emitted xs group))
  refine ⟨ds,cap,cap.read ?_ s closed⟩
  intro c mem
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp mem
  exact sound head ok filled limits f

end Render

end ViveProofs.Codes.Lookup.Producer
