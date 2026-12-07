-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Mapping

/-! A staged instruction shifts its authored margin and expands bound
    braced names in the remaining text. Its pieces retain the full
    source and column map, including unbound machine decorations. -/
namespace ViveProofs.Parser.Family.Assembly
open Vive.Surface.Frame (ExpandedRow RowOrigin)
open Vive.Surface.Frame.Assembly (expandLiteral)
open Std (HashMap)
open Diagnostics.Substitution (Segment emit fold_text fold_file fold_column)

def leading (row : String) (indent : Nat) (pad : String) : Diagnostics.Substitution.Segment :=
  ⟨row.toList.take indent, some pad⟩

def LiteralParts (file : String) (line : Nat) (env : HashMap String String) (row : String) (indent : Nat) :=
  Parts true file line env ((row.toList.take indent).length + 1) (row.toList.drop indent)

def LiteralOutcome (file : String) (o : RowOrigin) (row : String) (indent : Nat) (env : HashMap String String)
    (pad : String) (result : Except String ExpandedRow) :=
  ∃ parts, LiteralParts file o.number env row indent parts ∧
    result = parts.map (fun xs => (leading row indent pad :: xs).foldl emit ⟨"",o⟩)

theorem literal_iff : expandLiteral file o row indent env pad = result ↔ LiteralOutcome file o row indent env pad result := by
  have count : row.length - (row.drop indent).length = (row.toList.take indent).length := by
    change row.data.length - (row.drop indent).data.length = (row.data.take indent).length
    rw [Text.drop_eq, List.length_drop, List.length_take]
    omega
  have body : Text.Suffix (row.drop indent) 0 (row.toList.drop indent) := by
    change Text.Suffix (row.drop indent) 0 (row.data.drop indent)
    rw [←Text.drop_eq]
    exact Text.Suffix.start _
  unfold expandLiteral
  dsimp only
  rw [count]
  exact scan_iff body

theorem LiteralOutcome.rendered (h : LiteralOutcome file o row indent env pad (.ok out)) :
    ∃ xs, LiteralParts file o.number env row indent (.ok xs) ∧
      out = (leading row indent pad :: xs).foldl emit ⟨"",o⟩ := by
  obtain ⟨parts,ps,ok⟩ := h
  cases parts with
  | error _ => contradiction
  | ok xs => exact ⟨xs,ps,Except.ok.inj ok⟩

theorem LiteralOutcome.origin (h : LiteralOutcome file o row indent env pad (.ok out)) :
    out.origin.file = o.file ∧ out.origin.number = o.number := by
  obtain ⟨_,_,rfl⟩ := h.rendered
  exact fold_file _ _

theorem LiteralOutcome.mapping (h : LiteralOutcome file o row indent env pad (.ok out)) :
    ∃ xs, LiteralParts file o.number env row indent (.ok xs) ∧
      Mapping row o out (leading row indent pad :: xs) := by
  obtain ⟨xs,ps,rfl⟩ := h.rendered
  let segs := leading row indent pad :: xs
  refine ⟨xs,ps,fold_fragment segs _,?_,(fold_text segs ⟨"",o⟩).symm,fold_column segs o⟩
  rw [List.flatMap_cons,(Parts.source ps).1]
  exact List.take_append_drop _ _

theorem LiteralOutcome.refusal (h : LiteralOutcome file o row indent env pad (.error err)) :
    Refusal file o.number env 1 row.toList err := by
  obtain ⟨parts,ps,fail⟩ := h
  cases parts with
  | ok _ => contradiction
  | error e =>
    cases fail
    have fault := Parts.refusal ps
    rw [Nat.add_comm] at fault
    have both := Refusal.before (pre:=row.toList.take indent) fault
    simpa using both

end ViveProofs.Parser.Family.Assembly
