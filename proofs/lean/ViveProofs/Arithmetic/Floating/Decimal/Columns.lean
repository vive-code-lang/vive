-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Decimal.Literal
import ViveProofs.Parser.Decimal
import ViveProofs.CodeColumns.Projection
import ViveProofs.Codes.CHeader

/-!
# Decimal tokens and typed code attributes

A scanned floating token has a unique coefficient and decimal
exponent. `Meaning` adds the optional external sign and rounds
the exact ratio from the spelling. For every accepted floating
column cell, it characterizes the bits in the expanded word
table at the same source row. At the same schema position,
`header_cell` identifies the rounded source value with the
actual C argument in the exported callback macro.
-/

namespace ViveProofs.Arithmetic.Floating.Decimal

open Vive.IEEE (Precision Raw)
open Vive.Surface (lex lexMixed Token decimalBits?)
open Vive.Surface.Frame.CodeColumns

theorem lexed (read : lex path input line = .ok ts) (mem : t ∈ ts.toList) (dec : t.isDecimal) :
    ∃ n e, Literal t.text.toList n e ∧ ∀ p sign, Result p sign n e (interpreted p sign t.text) :=
  lexical_spec (Parser.lex_decimals read t mem dec)

theorem mixed (read : lexMixed path input line = .ok ts) (mem : t ∈ ts.toList) (dec : t.isDecimal) :
    ∃ n e, Literal t.text.toList n e ∧ ∀ p sign, Result p sign n e (interpreted p sign t.text) :=
  lexical_spec (Parser.lexMixed_decimals read t mem dec)

open Grammar.Lexer

private theorem base10_literal (h : Lexeme mode cs) (digit : (String.mk cs).front.isDigit)
    (base : (String.mk cs).startsWith "0x" = false) : ∃ n e, Literal cs n e := by
  cases cs with
  | nil => exact (Lexeme.not_nil h).elim
  | cons c rest =>
    change c.isDigit = true at digit
    cases h.as_number (by simpa [Digit,Char.isDigit] using digit) with
    | float spelling => exact lexical_read spelling
    | integer num =>
      cases num with
      | decimal digs => exact ⟨_, 0, by simpa using Literal.whole digs .absent⟩
      | @hex ds digits =>
        have pre := (Text.startsWith_iff (String.mk ('0' :: 'x' :: ds)) "0x").mpr ⟨ds,rfl⟩
        rw [pre] at base
        contradiction

theorem mixed_base10 (read : lexMixed path input line = .ok ts) (mem : t ∈ ts.toList) (dec : t.isBase10) :
    ∃ n e, Literal t.text.toList n e ∧ ∀ p sign, Result p sign n e (interpreted p sign t.text) := by
  simp only [Token.isBase10, Bool.and_eq_true, Bool.not_eq_true'] at dec
  rcases lexMixed_member read mem with end_ | spelling
  · rw [end_] at dec
    cases dec.1
  obtain ⟨n,e,form⟩ := base10_literal spelling dec.1 dec.2
  exact ⟨n,e,form,signed_spec form⟩

def minus (raw : List Char) : Bool := raw.head? == some '-'

def body (raw : List Char) : List Char := if minus raw then raw.drop 1 else raw

def Meaning (p : Precision) (raw : List Char) (bits : Raw p) : Prop :=
  ∃ n e, Literal (body raw) n e ∧ Result p (minus raw) n e bits

theorem Meaning.unique (h : Meaning p text a) (k : Meaning p text b) : a = b := by
  obtain ⟨_,_,x,h⟩ := h
  obtain ⟨_,_,y,k⟩ := k
  obtain ⟨rfl,rfl⟩ := x.unique y
  exact h.unique k

theorem leading (raw : String) : raw.startsWith "-" = minus raw.toList := by
  apply Bool.eq_iff_iff.mpr
  rw [Text.startsWith_iff]
  change (∃ rest, raw.toList = '-' :: rest) ↔ minus raw.toList
  cases raw.toList <;> simp [minus]

theorem magnitude (raw : String) : (CodeColumns.magnitude raw).toList = body raw.toList := by
  unfold CodeColumns.magnitude body
  rw [leading]
  split
  · exact Text.drop_eq raw 1
  · rfl

theorem accepted (ok : CodeColumns.Decimal raw) (p : Precision) :
    Meaning p raw.toList (CodeColumns.rounded p raw) := by
  obtain ⟨t,eof,read,eq,dec⟩ := ok
  obtain ⟨n,e,form,spec⟩ := mixed_base10 read (t := t) (by simp) dec
  rw [eq] at spec form
  rw [magnitude] at form
  refine ⟨n, e, form, ?_⟩
  rw [← leading]
  exact spec p _

theorem column_iff : decimalBits? p raw = some bits ↔ CodeColumns.Decimal raw ∧ Meaning p raw.toList bits := by
  rw [CodeColumns.decimal_iff]
  exact ⟨fun ⟨ok,eq⟩ => ⟨ok, eq.symm ▸ accepted ok _⟩, fun ⟨ok,h⟩ => ⟨ok,h.unique (accepted ok _)⟩⟩

/-- A typed cell represents either a decimal coefficient or a ratio
    of two whole decimal numerals, rounded once at the declared width. -/
inductive Cell (p : Precision) (raw : String) : Raw p → Prop
  | decimal (ok : CodeColumns.Decimal raw) (value : Meaning p raw.toList bits) : Cell p raw bits
  | ratio (ok : CodeColumns.Ratio raw n d) (value : Rounded p (minus raw.toList) n d 0 bits) : Cell p raw bits

theorem literal_iff : Cell p raw bits ↔ CodeColumns.Literal raw ∧ bits = CodeColumns.encoded p raw := by
  constructor
  · intro h
    cases h with
    | decimal dec meaning =>
      rw [dec.encoding]
      exact ⟨.inl dec,meaning.unique (accepted dec p)⟩
    | ratio form meaning =>
      rw [form.encoding,leading]
      exact ⟨.inr ⟨_,_,form⟩,((pack_iff form.positive).mpr meaning).symm⟩
  · rintro ⟨h,rfl⟩
    rcases h with dec | ⟨n,d,ratio⟩
    · rw [dec.encoding]; exact .decimal dec (accepted dec p)
    · rw [ratio.encoding,leading]; exact .ratio ratio (pack_spec _ _ _ _ _ ratio.positive)

theorem Cell.unique (h : Cell p raw a) (k : Cell p raw b) : a = b :=
  (literal_iff.mp h).2.trans (literal_iff.mp k).2.symm

theorem present (ok : CodeColumns.Literal raw) (p : Precision) : Cell p raw (CodeColumns.encoded p raw) :=
  literal_iff.mpr ⟨ok,rfl⟩

open Vive.Surface.Frame Vive.Source
open CodeColumns (carrier Schema typeName line)

theorem floating_table {c : Column} {j : Nat} (h : Schema d layout) (read : columns d locate = .ok fields)
    (ok : elaborate codes d locate = .ok out) (col : fields[j]? = some c) (typed : c.encoding = .floating p) :
    ∃ table ∈ out.toList.tail, table.header = line d.header ["table",c.name,typeName (.unsigned (carrier p))] ∧
      table.body.size = d.body.size - 1 ∧ ∀ k src, d.body[k+1]? = some src →
        ∃ bits, Cell p src.words.tail[j]! bits ∧ table.body[k]? = some (line src [toString bits.toNat]) := by
  obtain ⟨table,mem,head,size,entries⟩ := CodeColumns.floating_table h read ok col typed
  refine ⟨table,mem,head,size,fun k src idx => ?_⟩
  obtain ⟨dec,entry⟩ := entries k src idx
  exact ⟨_, present dec _, entry⟩

theorem header_cell {header : String} (c : Codes.CHeader.Certificate files path symbol header) {i j : Nat}
    (schema : c.expected.layout = some cols) (member : c.expected.group.members[i]? = some m)
    (field : cols[j]? = some col) (typed : col.encoding = .floating p) :
    ∃ line raw ts token bits,
      c.source.doc.body[i+1]? = some line ∧ line.words[j+1]? = some raw ∧ c.displays i ts ∧ ts[j+2]? = some token ∧
      Cell p raw bits ∧ Codes.CHeader.Exact p token bits ∧
      ∀ candidate, Cell p raw candidate ↔ Codes.CHeader.Exact p token candidate := by
  obtain ⟨line,raw,ts,token,arg,at_,source,issued,index,attr,spelling⟩ := c.cell schema member field
  rw [Codes.CHeader.Attribute, typed] at attr
  obtain ⟨valid,rfl⟩ := attr
  change Codes.CHeader.Exact p token (CodeColumns.encoded p raw) at spelling
  have rounded := present valid p
  exact ⟨line, raw, ts, token, _, at_, source, issued, index, rounded, spelling,
    fun _ => ⟨fun h => rounded.unique h ▸ spelling, fun h => spelling.unique h ▸ rounded⟩⟩

end ViveProofs.Arithmetic.Floating.Decimal
