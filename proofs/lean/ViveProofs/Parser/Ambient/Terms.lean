-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Ambient.Formula
import ViveProofs.Parser.Expression
import ViveProofs.Parser.Lists.Syntax

/-! A formula contains one expression. Native calls may instead use
    brackets around a nonempty comma list. Both forms consume EOF. -/
namespace ViveProofs.Parser.Ambient
open Vive.Surface (Cursor Token Expr expression)
open Vive.Source.Ambient (moreTerms expressions readFormulas)

private theorem more_iff : Reads moreTerms s xs t ↔ Commas (Reads (expression 1)) s xs t := by
  simp [moreTerms,accept_bind,commaList_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨comma,arr,tail,rfl⟩)
    · exact .stop no
    · have toCommas {xs} (r : Separated (Reads (expression 1)) (advance s) xs t) : Commas (Reads (expression 1)) s xs t := by
        cases r with | first a b => exact .more comma a b
      exact toCommas tail
  · intro h
    cases h with
    | stop no => exact .inl ⟨no,rfl,rfl⟩
    | @more s x u xs t comma a b => exact .inr ⟨comma,(x::xs).toArray,.first a b,rfl⟩

inductive Row (s : Cursor) : Bool → Expr × List Expr → Cursor → Prop
  | single (first : Phrase 1 s x u) (end_ : (token u).text = "<eof>") : Row s false (x,[]) (advance u)
  | group (first : Phrase 1 s x u) (more : Commas (Phrase 1) u xs v)
      (close : (token v).text = "]") (end_ : (token (advance v)).text = "<eof>") :
      Row s true (x,xs) (advance (advance v))

private theorem row_iff : Reads (expressions group) s out t ↔ Row s group out t := by
  have same : Reads (expression 1) = Phrase 1 := by funext s e t; exact propext phrase_iff
  cases group <;> simp [expressions,more_iff,same,and_assoc,exists_and_left]
  · constructor
    · rintro ⟨_,_,first,eof,rfl,rfl⟩; exact .single first eof
    · rintro ⟨first,eof⟩; exact ⟨_,_,first,eof,rfl,rfl⟩
  · constructor
    · rintro ⟨_,_,first,_,_,tail,close,eof,rfl,rfl⟩; exact .group first tail close eof
    · intro h
      cases h with | group a b close eof => exact ⟨_,_,a,_,_,b,close,eof,rfl,rfl⟩

def Terms (allow : Bool) (s : Cursor) (out : Expr × List Expr) (t : Cursor) :=
  if allow ∧ (token s).text = "[" then Row (advance s) true out t else Row s false out t

theorem terms_iff : Reads (readFormulas allow) s out t ↔ Terms allow s out t := by
  unfold Terms
  cases allow <;> by_cases open_ : (token s).text = "[" <;>
    simp [readFormulas,open_,accept_bind,row_iff]

theorem Terms.single (h : Terms false s row t) : row.2 = [] := by
  have only : Row s false row t := by simpa [Terms] using h
  cases only; rfl

end ViveProofs.Parser.Ambient
