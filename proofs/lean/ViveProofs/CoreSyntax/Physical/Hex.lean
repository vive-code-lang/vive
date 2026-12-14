-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.WordLiteral
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.Text.Natural
import ViveProofs.Text.Prefix

/-! The C0 hexadecimal numeral has a 0x or 0X prefix followed by
    consecutive ASCII digits. Accumulation computes a natural number. -/
namespace ViveProofs.CoreSyntax.Physical
open Vive.Core (hexPayload?)
open Vive.Core.ByteLiterals (hex)
open Grammar.ByteLiterals (Nibble hex_iff)
open Text (Natural Suffix leading_pair)

inductive Accumulate : Nat → List Char → Nat → Prop
  | done : Accumulate v [] v
  | digit (d : Nibble c n) (more : Accumulate (16*v+n) tail value) : Accumulate v (c::tail) value

def Digits (chars : List Char) (n : Nat) := chars ≠ [] ∧ Accumulate 0 chars n

def HexPrefix (s : String) := ∃ cs, s.toList = '0'::'x'::cs ∨ s.toList = '0'::'X'::cs

def Hexadecimal (s : String) (n : Nat) := HexPrefix s ∧ Digits (s.toList.drop 2) n

private theorem fold_none (cs : List Char) : cs.foldl hexPayload?.step none = none := by
  induction cs <;> simp_all [hexPayload?.step]

private theorem fold_iff (cs : List Char) :
    cs.foldl hexPayload?.step (some v) = some n ↔ Accumulate v cs n := by
  induction cs generalizing v with
  | nil =>
    simp only [List.foldl_nil,Option.some.injEq]
    exact ⟨fun h => by cases h; exact .done,fun h => by cases h; rfl⟩
  | cons c cs ih =>
    rw [List.foldl_cons]
    constructor
    · intro h
      cases e : hex c with
      | none => simp [hexPayload?.step,e,fold_none] at h
      | some d =>
        simp [hexPayload?.step,e] at h
        exact .digit (hex_iff.mp e) (ih.mp h)
    · intro h
      cases h with
      | digit d more => simpa [hexPayload?.step,hex_iff.mpr d] using ih.mpr more

theorem tail_iff (pre : HexPrefix s) : hexPayload? s = some n ↔ Digits (s.toList.drop 2) n := by
  have tail : Suffix s 2 (s.toList.drop 2) := by
    have input := Suffix.start s
    rcases pre with ⟨cs,eq | eq⟩ <;> rw [eq] at input ⊢ <;> exact input.tail.tail
  rw [hexPayload?,Suffix.foldl (i := ⟨2⟩) tail,Digits,←fold_iff]
  generalize s.toList.drop 2 = digits at tail ⊢
  cases digits with
  | nil => simp [String.atEnd,←tail.empty]
  | cons c cs => simp [String.atEnd,Nat.not_le.mpr tail.inside]

theorem prefix_iff : Vive.Core.hexPrefix s ↔ HexPrefix s := by
  simp only [Vive.Core.hexPrefix,HexPrefix,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_or_left,exists_or]
  exact or_congr (leading_pair (by decide) (by decide)) (leading_pair (by decide) (by decide))

private theorem first {s : String} (h : s.toList = c::cs) : s.front = c :=
  (show Suffix s 0 (c::cs) from h ▸ Suffix.start s).char

theorem HexPrefix.number (h : HexPrefix s) : s.front.isDigit := by
  obtain ⟨cs,h | h⟩ := h <;> rw [first h] <;> decide

theorem decimal_first (h : Natural s n) : s.front.isDigit := by
  cases e : s.toList with
  | nil => exact (h.present e).elim
  | cons c cs =>
    rw [first e]
    have d := h.digits c (by rw [e]; simp)
    simpa [Char.isDigit,Text.Digit] using d

theorem decimal_plain (h : Natural s n) : ¬HexPrefix s := by
  rintro ⟨cs,e | e⟩
  · exact (show ¬Text.Digit 'x' by unfold Text.Digit; decide) (h.digits 'x' (by rw [e]; simp))
  · exact (show ¬Text.Digit 'X' by unfold Text.Digit; decide) (h.digits 'X' (by rw [e]; simp))

end ViveProofs.CoreSyntax.Physical
