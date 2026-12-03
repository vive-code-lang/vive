-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Lexer
import ViveProofs.Grammar.Identifier

/-! Maximal character spans for the ASCII name and decimal
    classes of the scalar C fragment. -/
namespace ViveProofs.Renderer.Lexer
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Grammar.Lexical

def Stops (p : Char → Bool) (tail : List Char) := ∀ c, tail.head? = some c → p c = false

@[simp] theorem stops_nil : Stops p [] := by simp [Stops]
@[simp] theorem stops_cons : Stops p (x :: xs) ↔ p x = false := by simp [Stops]

theorem maximal (p : Char → Bool) (cs : List Char) :
    (∀ c ∈ cs.takeWhile p, p c) ∧ Stops p (cs.dropWhile p) := by
  induction cs with
  | nil => simp
  | cons c cs ih => cases ok : p c <;> simp_all

theorem consume (ok : ∀ c ∈ cs, p c = true) (end_ : Stops p tail) :
    (cs ++ tail).takeWhile p = cs ∧ (cs ++ tail).dropWhile p = tail := by
  induction cs with
  | nil => cases tail <;> simp_all
  | cons c cs ih =>
    have inputs := List.forall_mem_cons.mp ok
    simp [inputs.1,ih inputs.2]

def White (c : Char) := c = ' ' ∨ '\t' ≤ c ∧ c ≤ '\r'

theorem white_iff : spaces c = true ↔ White c := by simp [spaces,White]

theorem initial_iff : startsName c = true ↔ Initial c := Grammar.Lexical.initial_iff c

theorem continues_iff : continuesName c = true ↔ Subsequent c false := by
  rw [←subsequent_iff]
  simp [continuesName,startsName,Char.isAlphanum,or_assoc,or_left_comm,or_comm]

theorem digit_iff (c : Char) : c.isDigit = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq,UInt32.le_iff_toNat_le]
  rfl

private theorem start_range (h : startsName c) : 65 ≤ c.toNat := by
  simp only [startsName,Char.isAlpha,Char.isLower,Char.isUpper,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,UInt32.le_iff_toNat_le,beq_iff_eq] at h
  rcases h with (a|a)|rfl
  · exact a.1
  · exact Nat.le_trans (by decide : 65 ≤ 97) a.1
  · decide

private theorem space_range (h : spaces c) : c.toNat ≤ 32 := by
  rcases white_iff.mp h with rfl|⟨_,bound⟩
  · decide
  · exact Nat.le_trans (UInt32.le_iff_toNat_le.mp bound) (by decide : 13 ≤ 32)

theorem start_not_space (h : startsName c) : spaces c = false := by
  apply Bool.eq_false_iff.mpr
  intro space
  have := start_range h
  have := space_range space
  omega

theorem digit_not_space {c : Char} (h : c.isDigit) : spaces c = false := by
  apply Bool.eq_false_iff.mpr
  intro space
  have := (digit_iff c).mp h
  have := space_range space
  omega

theorem digit_not_start {c : Char} (h : c.isDigit) : startsName c = false := by
  apply Bool.eq_false_iff.mpr
  intro start
  have := start_range start
  have := (digit_iff c).mp h
  omega

def NameEnd := Stops continuesName
def NumberEnd := Stops fun c => continuesName c || c == '.'

theorem NumberEnd.digit (h : NumberEnd tail) : Stops Char.isDigit tail := by
  intro c got
  have := h c got
  simp only [continuesName,Bool.or_eq_false_iff] at this
  exact this.1.2

theorem NameEnd.present (h : Name (String.mk (c :: cs))) (end_ : NameEnd tail) :
    startsName c = true ∧ (cs ++ tail).takeWhile continuesName = cs ∧ (cs ++ tail).dropWhile continuesName = tail :=
  ⟨initial_iff.mpr h.1,consume (fun x ok => continues_iff.mpr (h.2 x ok)) end_⟩

end ViveProofs.Renderer.Lexer
