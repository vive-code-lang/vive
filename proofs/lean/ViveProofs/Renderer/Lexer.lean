-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Lexer.Composition

/-! Composable source fragments for operands, member accesses,
    parenthesized expressions and operators delimited by spaces. -/
namespace ViveProofs.Renderer.Lexer
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Grammar.Lexical (Name)

def Begins (s : String) := ∃ c, s.toList.head? = some c ∧ clear c

theorem Begins.append (h : Begins s) (tail : String) : Begins (s ++ tail) := by
  obtain ⟨c,first,ok⟩ := h
  refine ⟨c,?_,ok⟩
  change (s.toList ++ tail.toList).head? = some c
  rw [List.head?_append,first]
  rfl

theorem Begins.follows (first : Begins s) (prev : String) : Boundary (some (.symbol prev)) s.toList.head? := by
  obtain ⟨c,hit,ok⟩ := first
  rw [hit]
  exact symbol_before ok

/-- A fragment that begins after a punctuator and may be followed
    by a member access. These properties cover all emitted operands. -/
structure Atom (src : String) (ts : Tokens) : Prop where
  lexed : Lexed src ts
  start : Begins src
  nonempty : ts ≠ []
  dot : Boundary ts.getLast? (some '.')

theorem word (ok : Name s) : Atom s [.name s] := by
  refine ⟨name ok,?_,by simp,by rfl⟩
  rcases s with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  · exact ⟨c,rfl,clear_name (Bool.or_eq_true_iff.mpr (.inl (initial_iff.mpr ok.1)))⟩

theorem Lexed.before (h : Lexed prefix_ labels) (next_ : Lexed text ts) (ends : labels.getLast? = some (.symbol p))
    (first : Begins text) : Lexed (prefix_++text) (labels++ts) :=
  h.append next_ (by rw [ends]; exact first.follows _)

theorem Lexed.terminated (h : Lexed text ts) (next_ : Lexed suffix more)
    (sep : reset c) (first : suffix.toList.head? = some c) :
    Lexed (text ++ suffix) (ts ++ more) := h.append next_ (by rw [first]; exact separated _ sep)

theorem enclose (lead : Lexed prefix_ labels) (contents : Lexed text ts) (ends : labels.getLast? = some (.symbol last))
    (begin_ : Begins prefix_) (first : Begins text) :
    Atom (prefix_ ++ text ++ ")") (labels ++ ts ++ [.symbol ")"]) := by
  have head := lead.before contents ends first
  have close : Lexed ")" [.symbol ")"] := tokenize_iff.mp rfl
  exact ⟨head.terminated close (c := ')') (by decide) rfl,
    (begin_.append _).append _,by simp,by simp only [List.getLast?_append]; rfl⟩

theorem Atom.group (inner : Atom text ts) : Atom ("(" ++ text ++ ")") (.symbol "(" :: ts ++ [.symbol ")"]) :=
  enclose (labels := [.symbol "("]) (tokenize_iff.mp rfl) inner.lexed rfl ⟨'(',rfl,by decide⟩ inner.start

theorem Atom.indirect (inner : Atom text ts) :
    Atom ("(*" ++ text ++ ")") (.symbol "(" :: .symbol "*" :: ts ++ [.symbol ")"]) :=
  enclose (labels := [.symbol "(",.symbol "*"]) (tokenize_iff.mp rfl) inner.lexed rfl ⟨'(',rfl,by decide⟩ inner.start

theorem Atom.member (obj : Atom text ts) (id : Name field) :
    Atom (text ++ "." ++ field) (ts ++ [.symbol ".",.name field]) := by
  have mark : Lexed "." [.symbol "."] := tokenize_iff.mp rfl
  have member := mark.before (word id).lexed rfl (word id).start
  refine ⟨?_,(obj.start.append _).append _,by simp,?_⟩
  · rw [String.append_assoc]
    exact obj.lexed.append member obj.dot
  · simp only [List.getLast?_append]
    rfl

private theorem starts_number (n : Nat) : Begins (toString n) := by
  have digits := Wire.Numeral.rendered n
  cases h : (toString n).toList with
  | nil => exact (digits.nonempty h).elim
  | cons c cs =>
    refine ⟨c,?_,clear_name (Bool.or_eq_true_iff.mpr (.inr (digits.digits c ?_)))⟩ <;> rw [h] <;> simp

theorem constant (n : Nat) :
    Atom ("UINT64_C(" ++ toString n ++ ")") [.name "UINT64_C",.symbol "(",.number n,.symbol ")"] :=
  enclose (labels := [.name "UINT64_C",.symbol "("]) (tokenize_iff.mp rfl) (number n) rfl ⟨'U',rfl,by decide⟩ (starts_number n)

theorem Atom.binary (left : Atom a xs) (middle : Lexed op tokens) (right : Atom b ys) :
    Atom (a ++ " " ++ op ++ " " ++ b) (xs ++ tokens ++ ys) := by
  exact ⟨(left.lexed.spaced middle).spaced right.lexed,
    (((left.start.append _).append _).append _).append _,by simp [right.nonempty],by
      rw [List.getLast?_append]
      cases h : ys.getLast? with
      | none => have := right.nonempty; simp_all
      | some _ => simpa [h] using right.dot⟩

end ViveProofs.Renderer.Lexer
