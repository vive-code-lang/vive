-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Delimiter
import ViveProofs.Renderer.Lexer.Symbols
import ViveProofs.Renderer.Lexer.Decimal

/-! One step of the scalar C lexer consumes whitespace or a
    complete spelling at the longest permitted boundary. -/
namespace ViveProofs.Renderer.Lexer
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Grammar.Lexical (Name)

private theorem takeName_eq (s : String) (cs : List Char) :
    takeName s cs = (String.mk (s.toList ++ cs.takeWhile continuesName),cs.dropWhile continuesName) := by
  induction cs generalizing s with
  | nil => cases s; simp [takeName,String.toList]
  | cons x xs ih =>
    cases h : continuesName x <;> cases s <;> simp [takeName,h,ih,String.push,String.toList,List.append_assoc]
open Wire (Numeral)

inductive Piece : List Char → Option Token → List Char → Prop where
  | white (ok : White c) : Piece (c :: tail) none tail
  | name (ok : Name text) (last : NameEnd tail) : Piece (text.toList ++ tail) (some (.name text)) tail
  | numeral (valid : Numeral n ds) (mark : Ending n more token tail) : Piece (ds ++ more) (some token) tail
  | punct (sign : Symbol c cs token rest) : Piece (c::cs) (some token) rest

theorem Piece.shorter (h : Piece src token tail) : tail.length < src.length := by
  cases h with
  | white => simp
  | @name text _ valid _ =>
    have size : text.toList.length > 0 := by
      unfold Name at valid
      cases eq : text.toList <;> rw [eq] at valid <;> first | contradiction | simp
    rw [List.length_append]
    omega
  | numeral digits end_ =>
    have pos := List.length_pos_iff.mpr digits.nonempty
    have le := end_.length
    rw [List.length_append]
    omega
  | punct mark =>
    have le := mark.length
    rw [List.length_cons]
    omega

theorem Piece.advance (h : Piece src token tail) (acc : Tokens) (n : Nat) :
    scan (n+1) src acc = scan n tail (token.toList ++ acc) := by
  cases h with
  | white ok => simp [scan,white_iff.mpr ok]
  | @name text tail valid end_ =>
    rcases text with ⟨_ | ⟨x,xs⟩⟩
    · contradiction
    · obtain ⟨start,front,more⟩ := end_.present valid
      simp [scan,takeName_eq,start_not_space start,start,front,more]
  | @numeral v ds more tok tail valid mark =>
    cases ds with
    | nil => exact (valid.nonempty rfl).elim
    | cons x xs =>
      obtain ⟨head,digits⟩ := List.forall_mem_cons.mp valid.digits
      obtain ⟨taken,removed⟩ := consume digits mark.end_digits
      simp [scan,CoreSyntax.span_eq,head,digit_not_space head,digit_not_start head,taken,removed,
        decimal_iff.mpr valid,finish_iff.mpr mark]
  | punct sign =>
    obtain ⟨w,nil,num⟩ := sign.head.categories
    simp [scan,w,nil,num,symbol_iff.mpr sign]

theorem step (ok : scan (n+1) (c :: cs) acc = some result) :
    ∃ token tail, Piece (c::cs) token tail ∧ scan n tail (token.toList ++ acc) = some result := by
  rw [scan] at ok
  simp only [takeName_eq,CoreSyntax.span_eq] at ok
  split at ok
  · rename_i white
    exact ⟨_,_,.white (white_iff.mp white),ok⟩
  split at ok
  · rename_i starts
    obtain ⟨cont,stop⟩ := maximal continuesName cs
    have name : Name (String.mk (c :: cs.takeWhile continuesName)) :=
      ⟨initial_iff.mp starts,fun x h => continues_iff.mp (cont x h)⟩
    have h := Piece.name name stop
    simp only [String.toList,List.cons_append,List.takeWhile_append_dropWhile] at h
    exact ⟨_,_,h,ok⟩
  split at ok
  · obtain ⟨v,valid,ok⟩ := Option.bind_eq_some.mp ok
    obtain ⟨⟨t,tail⟩,last,ok⟩ := Option.bind_eq_some.mp ok
    have h := Piece.numeral (decimal_iff.mp valid) (finish_iff.mp last)
    simp only [List.cons_append,List.takeWhile_append_dropWhile] at h
    exact ⟨_,_,h,ok⟩
  · obtain ⟨⟨t,tail⟩,sign,ok⟩ := Option.bind_eq_some.mp ok
    exact ⟨_,_,.punct (symbol_iff.mp sign),ok⟩

end ViveProofs.Renderer.Lexer
