-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands.Words
import ViveProofs.Parser.Cursor

/-! Compound operand spelling, nesting, boundaries and diagnostics. -/
namespace ViveProofs.Parser.Operands
open Vive.Surface

/-- Compound operands balance explicit delimiters. A shift closes two
    consecutive type arguments. Outside that context it is kept as one
    physical spelling. The greater-than token can be an ordinary mark. -/
def shift (stack : List String) : String → Option (List String)
  | "(" => some (")" :: stack)
  | "[" => some ("]" :: stack)
  | "<" => some (">" :: stack)
  | ">>" => match stack with
    | ">" :: ">" :: rest => some rest
    | _ => some stack
  | ">" => match stack with
    | ">" :: rest => some rest
    | _ => some stack
  | ")" => match stack with
    | ")" :: rest => some rest
    | _ => none
  | "]" => match stack with
    | "]" :: rest => some rest
    | _ => none
  | _ => some stack

def Stop (stops stack : List String) (t : Token) : Prop :=
  stack = [] ∧ t.text ∈ stops ∨ t.text = "<eof>"

instance : Decidable (Stop stops stack t) := by unfold Stop; infer_instance

/-- The delimiter stack just after a finite prefix of a compound operand.
    Each visited token is inside a compound or is outside the stop set. -/
inductive Walk (stops : List String) : List String → List Token → List String → Prop
  | empty : Walk stops stack [] stack
  | next (read : ¬Stop stops stack t) (moved : shift stack t.text = some after)
      (rest : Walk stops after ts final) : Walk stops stack (t :: ts) final

def Terminal (stops stack : List String) (t : Token) : Prop := Stop stops stack t ∨ shift stack t.text = none

/-- A complete word has positive length, balanced delimiters, and ends
    only at an applicable stop token or the final marker. -/
def Compound (stops : List String) (xs : List Token) (next : Token) :=
  xs ≠ [] ∧ Walk stops [] xs [] ∧ Stop stops [] next

def render (tokens : List Token) := String.join (tokens.map Frame.symbolText)

def forward (s : Cursor) (n : Nat) := {s with pos := s.pos + n}

def input (s : Cursor) := s.tokens.toList.drop s.pos

def Ended (tokens : List Token) := ∃ t ∈ tokens, t.text = "<eof>"

theorem Walk.no_eof (h : Walk stops stack xs rest) : ∀ x ∈ xs, x.text ≠ "<eof>" := by
  induction h with
  | empty => simp
  | next live _ _ ih => exact List.forall_mem_cons.mpr ⟨fun e => live (.inr e), ih⟩

theorem Ended.until (h : Ended src) (stops stack : List String) :
    ∃ xs endStack next rest, src = xs ++ next :: rest ∧ Walk stops stack xs endStack ∧ Terminal stops endStack next := by
  induction src generalizing stack with
  | nil => simp [Ended] at h
  | cons t ts ih =>
    by_cases stop : Stop stops stack t
    · exact ⟨[], _, _, _, rfl, .empty, .inl stop⟩
    cases move : shift stack t.text with
    | none => exact ⟨[], _, _, _, rfl, .empty, .inr move⟩
    | some after =>
      have later : Ended ts := by
        obtain ⟨x,mem,eq⟩ := h
        rcases List.mem_cons.mp mem with rfl | m
        · exact (stop (.inr eq)).elim
        · exact ⟨x,m,eq⟩
      obtain ⟨xs,_,_,_,rfl,path,end_⟩ := ih later after
      exact ⟨t :: xs, _, _, _, rfl, .next stop move path, end_⟩

@[simp] theorem forward_zero : forward s 0 = s := rfl
@[simp] theorem forward_advance (s : Cursor) : forward (advance s) n = forward s (n+1) := by
  simp [forward, advance, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem input_advance (p : Cursor) : input (advance p) = (input p).tail := List.tail_drop.symm

theorem head (split : input s = t :: rest) : token s = t := by
  have h := congrArg List.head? split
  simp [input, List.head?_drop] at h
  simp [token, h]

theorem input_forward (s : Cursor) (n : Nat) : input (forward s n) = (input s).drop n := List.drop_drop.symm

theorem after (split : input s = xs ++ t :: rest) : token (forward s xs.length) = t := by
  apply head (rest := rest)
  rw [input_forward, split, List.drop_left]

/-- The selected prefix ends with exactly one of these outcomes. -/
def outcome (stops : List String) (path : String) (xs : List Token) (stack : List String) (at_ : Token) :
    Except String String :=
  if Stop stops stack at_ then
    match stack with
    | expected :: _ => failAt path at_.toSite "S_SYNTAX" s!"expected {expected}"
    | [] => if xs.isEmpty then failAt path at_.toSite "S_SYNTAX" "expected an operand" else .ok (render xs)
  else failAt path at_.toSite "S_SYNTAX" s!"unexpected {at_.text} in operand"

end ViveProofs.Parser.Operands
