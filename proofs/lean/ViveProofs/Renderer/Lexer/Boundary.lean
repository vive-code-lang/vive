-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Lexer.Sequence

/-! Conditions under which appending C source preserves the
    last token of a separately tokenized fragment. -/
namespace ViveProofs.Renderer.Lexer
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

def assigned := ["<<=", ">>="]

def stays (t : Token) (c : Char) : Bool :=
  match t with
  | .name _ => !continuesName c
  | .number _ | .unsignedInt _ | .unsigned _ => !(continuesName c || c == '.')
  | .symbol piece =>
    let next := piece ++ String.singleton c
    !outside.contains next && !pairTokens.contains next && !assigned.contains next

def Boundary : Option Token → Option Char → Bool
  | some tok, some c => stays tok c
  | _,_ => true

variable {extra : List Char}

theorem Stops.append (left : Stops p initial) (right : initial = [] → Stops p extra) :
    Stops p (initial ++ extra) := by
  cases initial <;> simp_all

private theorem name (h : Boundary (some (.name s)) xs.head?) : NameEnd xs := by
  cases xs <;> simp_all [Boundary,stays,NameEnd]

private theorem number (tag : t = Token.number n ∨ t = Token.unsigned n ∨ t = Token.unsignedInt n)
    (h : Boundary (some t) xs.head?) : NumberEnd xs := by
  cases xs <;> rcases tag with rfl|rfl|rfl <;> simp_all [Boundary,stays,NumberEnd]

private theorem Ending.extend (mark : Ending n middle t rest) (ok : rest = [] → Boundary (some t) extra.head?) :
    Ending n (middle++extra) t (rest++extra) := by
  cases mark with
  | plain h => exact .plain (Stops.append h (fun e => number (.inl rfl) (ok e)))
  | unsignedSmall h => exact .unsignedSmall (Stops.append h (fun e => number (.inr (.inr rfl)) (ok e)))
  | unsignedCapital h => exact .unsignedCapital (Stops.append h (fun e => number (.inr (.inr rfl)) (ok e)))
  | unsignedLong h => exact .unsignedLong (Stops.append h (fun e => number (.inr (.inl rfl)) (ok e)))
  | unsignedLongLong h => exact .unsignedLongLong (Stops.append h (fun e => number (.inr (.inl rfl)) (ok e)))

private theorem alone (ok : Boundary (some (.symbol (String.singleton c))) extra.head?) : Alone c extra := by
  intro y eq
  rw [eq] at ok
  simp [Boundary,stays] at ok
  exact ok.1

private theorem no_assign (ok : Boundary (some (.symbol p)) extra.head?) (a : Assignable p) :
    extra.head? ≠ some '=' := by
  intro eq
  rw [eq] at ok
  rcases a with rfl|rfl <;> contradiction

private theorem Symbol.extend (sign : Symbol c cs t rest) (ok : rest = [] → Boundary (some t) extra.head?) :
    Symbol c (cs ++ extra) t (rest ++ extra) := by
  cases sign with
  | one h single =>
    apply Symbol.one h
    cases cs with
    | nil => exact alone (ok rfl)
    | cons _ _ => exact single
  | two h can =>
    apply Symbol.two h
    cases rest with
    | nil => exact no_assign (ok rfl)
    | cons _ _ => exact can
  | assign h => exact .assign h

theorem Piece.extend (piece : Piece src t rest) (ok : rest = [] → Boundary t extra.head?) :
    Piece (src ++ extra) t (rest ++ extra) := by
  cases piece with
  | white h => exact .white h
  | name h stop =>
    rw [List.append_assoc]
    exact .name h (Stops.append stop (fun e => Lexer.name (ok e)))
  | numeral digits end_ => rw [List.append_assoc]; exact .numeral digits (end_.extend ok)
  | punct h => exact .punct (h.extend ok)

private theorem Segment.empty (p : Segment [] ts rest) : ts = [] := by
  cases p with
  | done => rfl
  | next h => have := h.shorter; simp at this

theorem Segment.extend (seg : Segment src ts rest) (ok : Boundary ts.getLast? extra.head?) :
    Segment (src ++ extra) ts (rest ++ extra) := by
  induction seg with
  | done => exact .done
  | @next tok_src tok tail more final piece segment ih =>
    apply Segment.next (piece.extend (fun nil => ?_))
    · apply ih
      rw [List.getLast?_append] at ok
      cases h : more.getLast? with
      | none => rfl
      | some _ => simpa [h] using ok
    · subst tail
      rw [segment.empty,List.append_nil] at ok
      cases tok <;> exact ok

theorem Lexed.append (left : Lexed a xs) (right : Lexed b ys)
    (ok : Boundary xs.getLast? b.toList.head?) : Lexed (a++b) (xs++ys) :=
  (Segment.extend left ok).append right

end ViveProofs.Renderer.Lexer
