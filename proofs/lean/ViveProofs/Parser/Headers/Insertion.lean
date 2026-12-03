-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax

/-! Direct normalization preserves the entire located input. Its
    only additions are punctuation at the following token's site. -/
namespace ViveProofs.Parser.Headers.Direct
open Vive.Surface (Token)

def Punctuation (x : String) := x = "(" ∨ x = "," ∨ x = ")"

inductive Insertion : List Token → List Token → Prop
  | empty : Insertion [] []
  | keep (tail : Insertion xs ys) : Insertion (t :: xs) (t :: ys)
  | supply (p : Punctuation x) (tail : Insertion (t :: xs) ys) :
      Insertion (t :: xs) (t.toSite.token x :: ys)

namespace Insertion

theorem same (xs : List Token) : Insertion xs xs := by
  induction xs with
  | nil => exact .empty
  | cons _ _ ih => exact .keep ih

theorem prior (xs : List Token) (h : Insertion ys zs) : Insertion (xs ++ ys) (xs ++ zs) := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .keep ih

theorem sublist (h : Insertion xs ys) : xs.Sublist ys := by
  induction h with
  | empty => exact .slnil
  | keep _ ih => exact ih.cons₂ _
  | supply _ _ ih => exact ih.cons _

theorem last (h : Insertion xs ys) : ys.getLast? = xs.getLast? := by
  induction h with
  | empty => rfl
  | keep _ ih => simp [List.getLast?_cons,ih]
  | supply _ _ ih => simp [List.getLast?_cons,ih]

def Origin (src : List Token) (t : Token) := t ∈ src ∨ ∃ x ∈ src, ∃ word, Punctuation word ∧ x.toSite.token word = t

theorem origin (h : Insertion xs ys) (mem : t ∈ ys) : Origin xs t := by
  induction h with
  | empty => simp at mem
  | keep _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact .inl (.head _)
    rcases ih tail with orig | ⟨x,member,more⟩
    · exact .inl (.tail _ orig)
    · exact .inr ⟨x,.tail _ member,more⟩
  | supply valid _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact .inr ⟨_,.head _,_,valid,rfl⟩
    · exact ih tail

theorem unchanged (h : Insertion xs ys) (pred : Token → Bool)
    (other : ∀ (t : Token) word, Punctuation word → pred (t.toSite.token word) = false) :
    ys.filter pred = xs.filter pred := by
  induction h with
  | empty => rfl
  | keep _ ih => simp [List.filter_cons,ih]
  | supply p _ ih => simp [other _ _ p,ih]

theorem sentinels (h : Insertion xs ys) :
    ys.filter (·.text == "<eof>") = xs.filter (·.text == "<eof>") := by
  apply unchanged h
  intro t w p
  rcases p with rfl | rfl | rfl <;> rfl

end Insertion
end ViveProofs.Parser.Headers.Direct
