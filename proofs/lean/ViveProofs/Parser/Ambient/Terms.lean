-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Ambient.Formula
import ViveProofs.Parser.Expression
import ViveProofs.Parser.Lists.Syntax

/-! A formula contains one expression. Native calls may instead use
    brackets around a nonempty comma list. Both forms consume EOF. -/
namespace ViveProofs.Parser.Ambient
open Vive.Surface (Cursor Token Expr expression)
open Vive.Source.Ambient (moreTerms expressions readFormulas)

abbrev Child := Cursor → Expr → Cursor → Prop
abbrev Tree := Phrase 1
abbrev Raw := Reads (expression 1)

private theorem more_iff : Reads moreTerms s xs t ↔ Commas Raw s xs t := by
  simp [moreTerms,accept_bind,commaList_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨comma,arr,tail,rfl⟩)
    · exact .stop no
    · have toCommas {xs} (r : Separated Raw (advance s) xs t) : Commas Raw s xs t := by
        cases r with | first a b => exact .more comma a b
      exact toCommas tail
  · intro h
    cases h with
    | stop no => exact .inl ⟨no,rfl,rfl⟩
    | @more s x u xs t comma a b => exact .inr ⟨comma,(x::xs).toArray,.first a b,rfl⟩

inductive Row (read : Child) (s : Cursor) : Bool → Expr × List Expr → Cursor → Prop
  | single (first : read s x u) (end_ : (token u).text = "<eof>") : Row read s false (x,[]) (advance u)
  | group (first : read s x u) (more : Commas read u xs v)
      (close : (token v).text = "]") (end_ : (token (advance v)).text = "<eof>") :
      Row read s true (x,xs) (advance (advance v))

private theorem row_iff : Reads (expressions group) s out t ↔ Row Raw s group out t := by
  cases group <;> simp [expressions,more_iff,and_assoc,exists_and_left]
  · constructor
    · rintro ⟨_,_,first,eof,rfl,rfl⟩; exact .single first eof
    · rintro ⟨first,eof⟩; exact ⟨_,_,first,eof,rfl,rfl⟩
  · constructor
    · rintro ⟨_,_,first,_,_,tail,close,eof,rfl,rfl⟩; exact .group first tail close eof
    · intro h
      cases h with | group a b close eof => exact ⟨_,_,a,_,_,b,close,eof,rfl,rfl⟩

private theorem tree_iff (ok : Ranked s.tokens) : Raw s e t ↔ Tree s e t := phrase_iff ok

private theorem commas_iff (ok : Ranked s.tokens) : Commas Raw s xs t ↔ Commas Tree s xs t := by
  constructor
  · intro h
    induction h with
    | stop no => exact .stop no
    | more yes first _ ih =>
      exact .more yes ((tree_iff (s:=advance _) ok).mp first) (ih ((readExpr_framed 1 first).tokens.symm ▸ ok))
  · intro h
    induction h with
    | stop no => exact .stop no
    | more yes first _ ih =>
      have read := (tree_iff (s:=advance _) ok).mpr first
      exact .more yes read (ih ((readExpr_framed 1 read).tokens.symm ▸ ok))

private theorem row_tree (ok : Ranked s.tokens) : Row Raw s b out t ↔ Row Tree s b out t := by
  constructor
  · intro h
    cases h with
    | single first eof => exact .single ((tree_iff ok).mp first) eof
    | group first rest close end_ =>
      exact .group ((tree_iff ok).mp first) ((commas_iff ((readExpr_framed 1 first).tokens.symm ▸ ok)).mp rest) close end_
  · intro h
    cases h with
    | single first eof => exact .single ((tree_iff ok).mpr first) eof
    | group first rest close end_ =>
      have read := (tree_iff ok).mpr first
      exact .group read ((commas_iff ((readExpr_framed 1 read).tokens.symm ▸ ok)).mpr rest) close end_

def Terms (allow : Bool) (s : Cursor) (out : Expr × List Expr) (t : Cursor) :=
  if allow ∧ (token s).text = "[" then Row Tree (advance s) true out t else Row Tree s false out t

theorem terms_iff (ok : Ranked s.tokens) : Reads (readFormulas allow) s out t ↔ Terms allow s out t := by
  unfold Terms
  cases allow <;> by_cases open_ : (token s).text = "[" <;>
    simp [readFormulas,open_,accept_bind,row_iff,row_tree ok,row_tree (s:=advance s) ok]

theorem Terms.single (h : Terms false s row t) : row.2 = [] := by
  have only : Row Tree s false row t := by simpa [Terms] using h
  cases only; rfl

end ViveProofs.Parser.Ambient
