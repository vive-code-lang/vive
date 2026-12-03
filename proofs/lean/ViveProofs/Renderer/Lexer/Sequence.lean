-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Lexer.Pieces

/-! Complete and prefix tokenizations of the scalar C subset.
    The production scanner’s fuel suffices for every derivation. -/
namespace ViveProofs.Renderer.Lexer
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

inductive Segment : List Char → Tokens → List Char → Prop where
  | done : Segment rest [] rest
  | next (piece : Piece src tok tail) (after : Segment tail ts rest) : Segment src (tok.toList ++ ts) rest

theorem Segment.append (h : Segment src ts mid) (k : Segment mid us tail) : Segment src (ts ++ us) tail := by
  induction h with
  | done => exact k
  | next piece _ ih => simpa only [List.append_assoc] using Segment.next piece (ih k)

theorem Piece.segment (h : Piece src tok tail) : Segment src tok.toList tail := by
  simpa using Segment.next h .done

private theorem reverse_one (token : Option Token) : token.toList.reverse = token.toList := by cases token <;> rfl

theorem Segment.scan (h : Segment cs tokens end_) (complete : end_ = []) (acc : Tokens) (sufficient : cs.length ≤ n) :
    Vive.C.Scalar.Lexer.scan n cs acc = some (acc.reverse ++ tokens) := by
  induction h generalizing n acc with
  | done => cases complete; simp [Vive.C.Scalar.Lexer.scan]
  | next piece _ ih =>
    have lt := piece.shorter
    cases n with
    | zero => omega
    | succ n =>
      rw [piece.advance,ih complete _ (by omega),List.reverse_append,reverse_one,List.append_assoc]

theorem of_scan (h : scan n cs acc = some result) :
    ∃ ts, Segment cs ts [] ∧ result = acc.reverse ++ ts := by
  induction n generalizing cs acc with
  | zero =>
    cases cs with
    | nil => exact ⟨[],.done,by simpa [scan] using h.symm⟩
    | cons => contradiction
  | succ n ih =>
    cases cs with
    | nil => exact ⟨[],.done,by simpa [scan] using h.symm⟩
    | cons c cs =>
      obtain ⟨head,tail,piece,read⟩ := step h
      obtain ⟨more,after,all⟩ := ih read
      exact ⟨_,.next piece after,by simpa [reverse_one] using all⟩

def Lexed (text : String) (tokens : Tokens) := Segment text.toList tokens []

/-- The scalar C lexer emits exactly the streams of the maximal
    name, canonical decimal, unsigned suffix and symbol grammar. -/
theorem tokenize_iff : tokenize text = some tokens ↔ Lexed text tokens := by
  constructor
  · intro h
    obtain ⟨ts,seg,rfl⟩ := of_scan h
    exact seg
  · intro h
    exact Segment.scan h rfl [] (Nat.le_refl _)

theorem rejected_iff : tokenize text = none ↔ ¬∃ tokens, Lexed text tokens := by
  simp only [←tokenize_iff]
  cases tokenize text <;> simp

theorem Lexed.unique (p : Lexed t a) (q : Lexed t b) : a = b :=
  Option.some.inj ((tokenize_iff.mpr p).symm.trans (tokenize_iff.mpr q))

end ViveProofs.Renderer.Lexer
