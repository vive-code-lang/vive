-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Text
import ViveProofs.Codes.Lookup.Producer.Fields
import ViveProofs.CoreSyntax.Physical.Tables.Series

/-! Every generated numeral is read as one scalar of the
    chosen table width. Group and suffix form one Core name. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
namespace Render
open Vive.Core (WordWidth)
open CoreSyntax CoreSyntax.Physical

def width (n : Nat) : WordWidth :=
  if n < 256 then .u8 else if n < 65536 then .u16 else if n < 2^32 then .u32 else .u64

theorem spelling (n : Nat) : Tables.spelling (width n) = Packing.width n := by
  unfold width Packing.width Packing.cellBytes
  repeat first | rfl | split

theorem enough (fits : n < 2^64) : n < 2^(width n).bits := by
  unfold width
  split <;> (try split) <;> (try split) <;> assumption

theorem decimal (fit : n < 2^64) (bound : n < 2^w.bits) :
    Tables.Entry w (toString n) [n.toUInt64] :=
  .one (.rendered fit) (by simpa [Tables.Fits,Nat.mod_eq_of_lt fit])

theorem series (ns : List Nat) (fits : limit < 2^64) (bound : ∀ n ∈ ns, n ≤ limit) :
    Tables.Series (Tables.Entry (width limit)) (ns.map toString) (ns.map Nat.toUInt64) := by
  induction ns with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨lt,more⟩ := List.forall_mem_cons.mp bound
    exact .cons (decimal (Nat.lt_of_le_of_lt lt fits) (Nat.lt_of_le_of_lt lt (enough fits))) (ih more)

structure Column where
  group : String
  field : Field
  ns : List Nat
  limit : Nat

def ofImage (group : String) (f : Field) (t : Packing.Image) : Column := ⟨group,f,f.values t,f.bound t⟩

def column (group : String) (f : Field) (xs : Array Item) := ofImage group f (Packing.generate xs)

def Column.name (c : Column) := c.group ++ "_" ++ c.field.suffix

def Column.header (c : Column) := s!"table {c.group}_{c.field.suffix} {Packing.width c.limit}"

def Column.lines (c : Column) := [c.header,text c.ns]

def Column.table (c : Column) : Vive.Core.WordTable :=
  ⟨width c.limit,(c.ns.map Nat.toUInt64).toArray⟩

theorem table_words : (column group f xs).table.words = f.read (generated xs) :=
  Array.toList_inj.mp (Field.read_eq f).symm

theorem table_count : (column group f xs).ns.length = (f.read (generated xs)).size := by
  rw [← table_words (group:=group)]
  simp [Column.table]

theorem table_eq [ToString α] (xs : Array α) (g suffix : String) (bound : Nat) :
    Packing.table g suffix xs bound =
      #[s!"table {g}_{suffix} {Packing.width bound}", "  " ++ String.intercalate " " (xs.toList.map toString)] := by
  have go (xs : List α) (s : String) :
      (xs.foldl (fun out n => out.push ' ' ++ toString n) ("  " ++ s)) =
        "  " ++ String.intercalate.go s " " (xs.map toString) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih => exact ih (s ++ " " ++ toString x)
  unfold Packing.table
  rw [←Array.foldl_toList]
  rcases xs with ⟨_ | ⟨x,xs⟩⟩
  · rfl
  · exact congrArg (fun row => #[_,row]) (go xs (toString x))

theorem Column.rendered (c : Column) : Packing.table c.group c.field.suffix c.ns.toArray c.limit = c.lines.toArray :=
  table_eq ..

theorem rendered (xs : Array Item) (group : String) :
    (tables group xs).1.toList = fields.flatMap (fun f => (column group f xs).lines) := by
  simp [tables,Packing.Image.render,table_eq,fields,column,ofImage,Column.lines,Column.header,text,Field.values,Field.suffix,Field.bound]
  rfl

private instance named (s : String) : Decidable (Header.Name s) := by
  unfold Header.Name Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  split <;> infer_instance

theorem suffix_name (f : Field) : Header.Name f.suffix := by cases f <;> decide
theorem width_name (w : WordWidth) : Header.Name (Tables.spelling w) := by cases w <;> decide

theorem Column.named (c : Column) (n : Header.Name c.group) : Header.Name c.name :=
  join_name (join_name n (by decide : Header.Name "_")) (suffix_name c.field)

private theorem raw (s : String) : toString s = s := rfl

theorem Column.header_eq (c : Column) :
    c.header = String.intercalate " " ["table",c.name,Tables.spelling c.table.width] := by
  rw [show c.table.width = width c.limit from rfl,spelling]
  apply String.ext
  simp [Column.header,Column.name,raw,String.intercalate,String.intercalate.go,String.append]

theorem Column.header_tokens (c : Column) (n : Header.Name c.group) :
    Vive.Source.tokens c.header = ["table",c.name,Tables.spelling c.table.width] := by
  rw [c.header_eq]
  apply tokens
  simp
  exact ⟨plain (by decide),plain (c.named n),plain (width_name _)⟩

structure Sound (c : Column) : Prop where
  name : Header.Name c.group
  nonempty : 0 < c.ns.length
  room : c.ns.length ≤ Vive.Core.TableSpec.maxCount
  fits : c.limit < 2^64
  elements : ∀ n ∈ c.ns, n ≤ c.limit

theorem sound (name : Header.Name group) (ok : Admissible xs) (nonempty : 0 < xs.size) (limits : Limits xs) (f : Field) :
    Sound (column group f xs) :=
  ⟨name,by rw [table_count]; exact positive nonempty ok f,by rw [table_count]; exact Limits.iff_sizes.mp limits f,
    f.fits ok limits.capacity,fun _ h => f.inside h⟩

theorem Sound.series (ok : Sound c) :
    Tables.Series (Tables.Entry c.table.width) (Vive.Source.tokens (text c.ns)) c.table.words.toList := by
  rw [tokens_text]
  exact Render.series _ ok.fits ok.elements

end Render

end ViveProofs.Codes.Lookup.Producer
