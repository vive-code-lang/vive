-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Projection.Rows
import ViveProofs.CodeColumns.Cells
import ViveProofs.CoreSyntax.Layouts.Order

/-! A projected splice selects one visible byte column. The result
    preserves all its encoded cells in declaration order. -/
namespace ViveProofs.Parser.Family.Projection
open Vive.Surface.Frame Vive.Surface.Frame.CodeProjection
open Vive.Core.Result (bind_ok)
open CoreSyntax.Layouts (Matches)
open Vive.Surface.Frame.CodeColumns (Column byteToken)

def Payload (a : CodeGroup.Attributes) (j : Nat) (row : Vive.Source.Line) (hex : String) :=
  ∃ raw, row.words[j+1]? = some raw ∧
    match a with
    | .compiled _ => hex = raw
    | .source .. => ∃ data, Grammar.ByteCells.Literal raw data ∧ hex = Text.Hex.encode data

private theorem value (a : CodeGroup.Attributes) (j : Nat) (row : Vive.Source.Line) (hex : String)
    (bytes : col.encoding = .bytes)
    (h : Vive.Surface.Frame.CodeColumns.byteValue a col j row = .ok hex) : Payload a j row hex := by
  cases col with
  | mk name enc =>
    cases bytes
    unfold Vive.Surface.Frame.CodeColumns.byteValue at h
    split at h <;> try contradiction
    rename_i raw read
    refine ⟨raw,read,?_⟩
    cases a with
    | source => exact (ViveProofs.CodeColumns.bytes_iff ..).mp h
    | compiled => cases h; rfl

def Joined (codes : Codes) (label token : String) :=
  ∃ family field group attrs d cs j, ∃ parts : List String,
    label.splitOn "." = [family,field] ∧ codes.group? family = some group ∧ group.attributes = some attrs ∧
    Vive.Surface.Frame.CodeColumns.readAttributes attrs = .ok d ∧
    Vive.Surface.Frame.CodeColumns.columns d id = .ok cs ∧
    cs[j]?.map Column.name = some (d.header.words[1]! ++ "_" ++ field) ∧ cs[j]!.encoding = .bytes ∧
    Matches (Payload attrs j) (d.body.extract 1 d.body.size).toList parts ∧ token = byteToken (String.join parts)

private theorem selected (h : Vive.Surface.Frame.CodeColumns.byteIndex? cs family field = some j) :
    cs[j]?.map Column.name = some (family ++ "_" ++ field) ∧ cs[j]!.encoding = .bytes := by
  unfold Vive.Surface.Frame.CodeColumns.byteIndex? at h
  obtain ⟨hi,ok,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  simp only [getElem?_pos cs j hi,Option.map_some,getElem!_pos cs j hi,ok.1,true_and]
  cases enc : cs[j].encoding <;> simp_all

theorem joined {label token : String} (h : Vive.Surface.Frame.CodeColumns.joinedColumn codes label = .ok token) :
    Joined codes label token := by
  unfold Vive.Surface.Frame.CodeColumns.joinedColumn at h
  split at h <;> try contradiction
  rename_i family field label_
  split at h <;> try contradiction
  rename_i group visible
  split at h <;> try contradiction
  rename_i attrs schema
  obtain ⟨d,body,h⟩ := bind_ok h
  obtain ⟨cs,cols,h⟩ := bind_ok h
  split at h <;> try contradiction
  rename_i j index
  obtain ⟨parts,read,h⟩ := bind_ok h
  cases h
  obtain ⟨name,bytes⟩ := selected index
  exact ⟨family,field,group,attrs,d,cs,j,parts.toList,label_,visible,schema,body,cols,name,bytes,
    Matches.array (fun row hex => value attrs j row hex bytes) read,rfl⟩

def Pieces (codes : Codes) (inside : Bool) : List String → List String → Prop
  | [], ys => ys = []
  | token::rest, ys =>
    ∃ part more, ys = part::more ∧
      (if inside && token.startsWith ".." && token != ".." then Joined codes (token.drop 2) part else part = token) ∧
      Pieces codes (token == "(" || (inside && token != ")")) rest more

theorem pieces (h : splicePieces codes inside xs = .ok ys) : Pieces codes inside xs ys := by
  induction xs generalizing inside ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [splicePieces] at h
    split at h
    · rename_i test
      obtain ⟨part,read,h⟩ := bind_ok h
      obtain ⟨more,made,h⟩ := bind_ok h
      cases h
      exact ⟨part,more,rfl,by simpa [test] using joined read,ih made⟩
    · rename_i test
      simp only [pure_bind] at h
      obtain ⟨more,made,h⟩ := bind_ok h
      cases h
      exact ⟨x,more,rfl,by simp [test],ih made⟩

def Rewritten (codes : Codes) (before after_ : ExpandedRow) :=
  after_ = before ∨ ∃ words, Pieces codes false (Vive.Source.tokens before.text) words ∧
    after_ = ⟨"  " ++ String.intercalate " " words,{number:=before.origin.number}⟩

theorem rewritten (h : spliceRow codes path row = .ok result) : Rewritten codes row result := by
  unfold spliceRow at h
  split at h
  · simp only [pure_bind] at h
    split at h <;> try contradiction
    rename_i words made
    split at h
    · cases h; exact .inl rfl
    · cases h; exact .inr ⟨_,pieces made,rfl⟩
  · cases h; exact .inl rfl

end ViveProofs.Parser.Family.Projection
