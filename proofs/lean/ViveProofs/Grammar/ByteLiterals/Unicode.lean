-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import ViveProofs.Grammar.ByteLiterals.Spelling

/-! The Unicode reader consumes exactly a nonempty sequence of hex
    digits and the closing brace. Its cursor points at the remainder. -/
namespace ViveProofs.Grammar.ByteLiterals
open Vive.Core.ByteLiterals
open Lexical (hexCode)

theorem exhausted {i : String.Pos} (h : Text.Suffix s i.byteIdx []) :
    s.atEnd i = true := by simp [String.atEnd,h.empty]

theorem current {i : String.Pos} (h : Text.Suffix s i.byteIdx (c :: cs)) :
    s.atEnd i = false ∧ s.get i = c := by
  exact ⟨by simpa [String.atEnd] using h.inside,h.char⟩

private theorem read_digits {i start : String.Pos} (advanced : start.byteIdx < i.byteIdx)
    (h : Text.Suffix s i.byteIdx (ds ++ '}' :: rest))
    (live : ds ≠ [] ∨ (acc : Option Nat).isSome)
    (val : hexCode ds (acc.getD 0) = some n) (valid : n.isValidChar) :
    ∃ stop, unicode.digits s start i advanced acc = .ok (Char.ofNat n,stop) ∧
      Text.Suffix s stop.val.byteIdx rest := by
  induction ds generalizing i acc with
  | nil =>
    cases acc with
    | none => simp at live
    | some a =>
      cases Option.some.inj val
      change a.isValidChar at valid
      rw [unicode.digits.eq_1]
      simp [current h,valid,pure,Except.pure]
      exact h.next_tail
  | cons c ds ih =>
    obtain ⟨d,digit,more⟩ := Option.bind_eq_some.mp val
    have next : start.byteIdx < (s.next i).byteIdx := Nat.lt_trans advanced (s.lt_next i)
    have keep : c ≠ '}' := by rintro rfl; simp [hex] at digit
    rw [unicode.digits.eq_1]
    simpa [current h,keep,digit] using ih next h.next_tail (acc := some (acc.getD 0 * 16 + d)) (.inr rfl) more

theorem read_unicode {i : String.Pos} (h : Text.Suffix s i.byteIdx ('{' :: (ds ++ '}' :: rest)))
    (live : ds ≠ []) (value : hexCode ds 0 = some n) (valid : n.isValidChar) :
    ∃ stop, unicode s i = .ok (Char.ofNat n, stop) ∧ Text.Suffix s stop.val.byteIdx rest := by
  rw [unicode,if_pos (beq_iff_eq.mpr (current h).2)]
  exact read_digits (s.lt_next i) h.next_tail (.inl live) value valid

private theorem of_digits {i start : String.Pos} {stop : { t : String.Pos // start.byteIdx < t.byteIdx }}
    {advanced : start.byteIdx < i.byteIdx} (h : Text.Suffix s i.byteIdx cs)
    (hit : unicode.digits s start i advanced acc = .ok (scalar, stop)) :
    ∃ ds rest n, cs = ds ++ '}' :: rest ∧ (ds ≠ [] ∨ acc.isSome) ∧
      hexCode ds (acc.getD 0) = some n ∧ n.isValidChar ∧ scalar = Char.ofNat n ∧
      Text.Suffix s stop.val.byteIdx rest := by
  induction cs generalizing i acc with
  | nil => rw [unicode.digits.eq_1] at hit; simp [exhausted h] at hit
  | cons c cs ih =>
    rw [unicode.digits.eq_1] at hit
    by_cases close : c = '}'
    · subst c
      cases acc with
      | none => simp [current h] at hit
      | some n =>
        simp [current h,pure,Except.pure] at hit
        split at hit <;> try contradiction
        rename_i valid
        cases Except.ok.inj hit
        exact ⟨[],cs,n,rfl,.inr rfl,rfl,valid,rfl,h.next_tail⟩
    · cases digit : hex c with
      | none => simp [current h,close,digit] at hit
      | some d =>
        simp [current h,close,digit] at hit
        obtain ⟨ds,rest,n,rfl,_,more,tail⟩ := ih h.next_tail hit
        exact ⟨c :: ds,rest,n,rfl,.inl (by simp),by rw [hexCode,digit]; exact more,tail⟩

theorem of_unicode {i : String.Pos} {stop : { t : String.Pos // i.byteIdx < t.byteIdx }} (h : Text.Suffix s i.byteIdx cs)
    (hit : unicode s i = .ok (scalar, stop)) :
    ∃ ds rest n, cs = '{' :: (ds ++ '}' :: rest) ∧ ds ≠ [] ∧
      hexCode ds 0 = some n ∧ n.isValidChar ∧ scalar = Char.ofNat n ∧
      Text.Suffix s stop.val.byteIdx rest := by
  cases cs with
  | nil =>
    have empty : s.get i = default := h.get
    simp [unicode,empty] at hit
  | cons c cs =>
    unfold unicode at hit
    split at hit <;> try contradiction
    rename_i mark
    have eq : c = '{' := (current h).2.symm.trans (beq_iff_eq.mp mark)
    obtain ⟨ds,rest,n,rfl,live,tail⟩ := of_digits h.next_tail hit
    exact ⟨ds,rest,n,by rw [eq],live.resolve_right (by decide),tail⟩

end ViveProofs.Grammar.ByteLiterals
