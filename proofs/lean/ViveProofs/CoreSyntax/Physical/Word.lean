-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Hex

/-! A typed C0 operand is a word literal exactly when its decimal
    or hexadecimal value fits 64 bits. Malformed hex and overflows
    receive their own diagnostics. Other tokens remain operands. -/
namespace ViveProofs.CoreSyntax.Physical
open Vive.Core (wordLiteral? hexPayload?)
open Text (Natural toNat_iff)

def Numeral (s : String) (n : Nat) := Natural s n ∨ Hexadecimal s n

def malformed (s : String) := s!"malformed hexadecimal word literal '{s}'"
def exceeded (s : String) := s!"word literal '{s}' is out of range"

inductive Outcome (s : String) : Except String (Option UInt64) → Prop
  | literal (num : Numeral s n) (fits : n < 2^64) : Outcome s (.ok (some n.toUInt64))
  | overflow (num : Numeral s n) (wide : 2^64 ≤ n) : Outcome s (.error (exceeded s))
  | invalid (pre : HexPrefix s) (empty : ¬∃ n, Hexadecimal s n) : Outcome s (.error (malformed s))
  | operand (noHex : ¬HexPrefix s) (noDigit : ¬∃ n, Natural s n) : Outcome s (.ok none)

private theorem number (h : Numeral s n) :
    wordLiteral? s = if n < 2^64 then .ok (some n.toUInt64) else .error (exceeded s) := by
  rcases h with dec | ⟨pre,hex⟩
  · have no : Vive.Core.hexPrefix s = false :=
      Bool.eq_false_iff.mpr (fun m => decimal_plain dec (prefix_iff.mp m))
    simp [wordLiteral?,Vive.Core.readWord?,decimal_first dec,no,toNat_iff s |>.mpr dec,bind,Except.bind,pure,Except.pure,exceeded]
  · simp [wordLiteral?,Vive.Core.readWord?,pre.number,prefix_iff.mpr pre,(tail_iff pre).mpr hex,bind,Except.bind,pure,Except.pure,exceeded]

theorem Outcome.read (h : Outcome s out) : wordLiteral? s = out := by
  cases h with
  | literal num fits => rw [number num,if_pos fits]
  | overflow num wide => rw [number num,if_neg (Nat.not_lt_of_ge wide)]
  | invalid pre empty =>
    have no : hexPayload? s = none := by
      cases eq : hexPayload? s with
      | none => rfl
      | some n => exact (empty ⟨n,pre,(tail_iff pre).mp eq⟩).elim
    simp [wordLiteral?,Vive.Core.readWord?,pre.number,prefix_iff.mpr pre,no,malformed]; rfl
  | operand noHex noDigit =>
    have no : s.toNat? = none := by
      cases eq : s.toNat? with
      | none => rfl
      | some n => exact (noDigit ⟨n,(toNat_iff s).mp eq⟩).elim
    have plain : Vive.Core.hexPrefix s = false :=
      Bool.eq_false_iff.mpr (fun m => noHex (prefix_iff.mp m))
    simp [wordLiteral?,Vive.Core.readWord?,plain,no,bind,Except.bind,pure,Except.pure]

theorem classify (s : String) : ∃ out, Outcome s out := by
  by_cases typed : ∃ n, Numeral s n
  · obtain ⟨n,word⟩ := typed
    by_cases fits : n < 2^64
    · exact ⟨_,.literal word fits⟩
    · exact ⟨_,.overflow word (Nat.le_of_not_gt fits)⟩
  · by_cases pre : HexPrefix s
    · exact ⟨_,.invalid pre (by rintro ⟨n,h⟩; exact typed ⟨n,.inr h⟩)⟩
    · exact ⟨_,.operand pre (by rintro ⟨n,h⟩; exact typed ⟨n,.inl h⟩)⟩

theorem outcome_iff : wordLiteral? s = out ↔ Outcome s out := by
  obtain ⟨_,chosen⟩ := classify s
  exact ⟨fun h => chosen.read.symm.trans h ▸ chosen,Outcome.read⟩

theorem word_iff : wordLiteral? s = .ok (some w) ↔ Numeral s w.toNat := by
  rw [outcome_iff]
  constructor
  · intro h
    cases h with
    | literal num fits => simpa [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt fits] using num
  · intro h
    simpa using Outcome.literal h w.toNat_lt

def Alphabet (c : Char) :=
  c = 'x' ∨ c = 'X' ∨ Text.Digit c ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 70) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102)

theorem Accumulate.alphabet (h : Accumulate v cs n) : ∀ c ∈ cs, Alphabet c := by
  induction h with
  | done => simp
  | digit d _ ih =>
    intro c mem
    rcases List.mem_cons.mp mem with eq | tail
    case inr => exact ih _ tail
    subst c
    unfold Grammar.ByteLiterals.Nibble at d
    unfold Alphabet Text.Digit
    rcases d with ⟨lo,hi,_⟩ | ⟨lo,hi,_⟩ | ⟨lo,hi,_⟩
    · exact .inr (.inr (.inl ⟨lo,hi⟩))
    · exact .inr (.inr (.inr (.inl ⟨lo,hi⟩)))
    · exact .inr (.inr (.inr (.inr ⟨lo,hi⟩)))

theorem Numeral.alphabet (h : Numeral s n) : ∀ c ∈ s.toList, Alphabet c := by
  rcases h with dec | ⟨⟨_,eq | eq⟩,_,rest⟩
  · exact fun c mem => .inr (.inr (.inl (dec.digits c mem)))
  all_goals rw [eq] at rest ⊢
  all_goals intro c mem
  all_goals simp only [List.mem_cons] at mem
  all_goals rcases mem with rfl | rfl | mem <;> first | exact rest.alphabet _ mem | unfold Alphabet Text.Digit; decide

theorem Numeral.excludes (h : Numeral s n) (bad : ¬Alphabet c) : c ∉ s.toList := fun mem => bad (h.alphabet c mem)

end ViveProofs.CoreSyntax.Physical
