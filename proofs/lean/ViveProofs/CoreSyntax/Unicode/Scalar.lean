-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Lexicon
import ViveProofs.Text.Encoding
import ViveProofs.Grammar.Lexer.Ascii

/-! The physical Core scanner treats punctuation as ASCII. On a
    non-ASCII scalar its continuation bytes are all data. One step
    of the character grammar therefore accounts for the whole scalar. -/

namespace ViveProofs.CoreSyntax.Unicode
open ViveProofs.Text

def Whitespace (c : Char) := c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n'

instance (c : Char) : Decidable (Whitespace c) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

def Ends (m : Mode) (c : Char) :=
  m.quote = .outside ∧ (c = '#' ∨ m.depth = 0 ∧ (Whitespace c ∨ c = '(' ∨ c = ')'))

instance (m : Mode) (c : Char) : Decidable (Ends m c) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ (_ ∧ (_ ∨ _ ∨ _)))))

def advance (m : Mode) (c : Char) : Mode :=
  match m.quote with
  | .escaped => {m with quote := .quoted}
  | .quoted =>
    if c = '"' then {m with quote := .outside}
    else if c = '\\' then {m with quote := .escaped}
    else m
  | .outside =>
    if c = '"' then {m with quote := .quoted}
    else if c = ':' then {m with dimensions := true}
    else if c = '<' ∨ (m.dimensions ∧ c = '[') then {m with depth := m.depth+1}
    else if c = '>' ∨ (m.dimensions ∧ c = ']') then {m with depth := m.depth-1}
    else m

theorem byte_head (suffix : Suffix s i (c :: tail)) : byte s i = lead c := by
  rw [byte_at _ _ suffix.inside, suffix.getByte]

theorem byte_is (suffix : Suffix s i (c :: tail)) (d : Char) (small : d.toNat < 128) :
    byte s i = d.toNat.toUInt8 ↔ c = d := by
  rw [byte_head suffix]
  exact Grammar.Lexer.lead_eq small

theorem space_iff (h : Suffix s i (c :: cs)) : Space (byte s i) ↔ Whitespace c := by
  simp only [Space, Whitespace, ← byte_is h ' ' (by decide), ← byte_is h '\t' (by decide),
    ← byte_is h '\r' (by decide), ← byte_is h '\n' (by decide)]
  rfl

theorem ends_iff (h : Suffix s i (c :: cs)) : m.ends (byte s i) ↔ Ends m c := by
  simp only [Mode.ends, Ends, space_iff h, ← byte_is h '#' (by decide),
    ← byte_is h '(' (by decide), ← byte_is h ')' (by decide)]
  rfl

theorem consume_eq (h : Suffix s i (c :: cs)) : m.consume (byte s i) = advance m c := by
  unfold Mode.consume advance
  simp only [← byte_is h '"' (by decide), ← byte_is h '\\' (by decide),
    ← byte_is h '<' (by decide), ← byte_is h '>' (by decide), ← byte_is h ':' (by decide),
    ← byte_is h '[' (by decide), ← byte_is h ']' (by decide)]
  rfl

theorem interior (suffix : Suffix s i (c :: tail)) (nonzero : 0 < j) (size : j < c.utf8Size) :
    128 ≤ (byte s (i+j)).toNat := by
  rw [byte_at _ _ (suffix.bound size)]
  exact (suffix.interior size (by omega)).1

private theorem after_lead (m : Mode) (wide : 1 < c.utf8Size) : (advance m c).quote ≠ .escaped := by
  have ne : c ≠ '\\' := by
    intro same
    rw [same, show '\\'.utf8Size = 1 from rfl] at wide
    omega
  cases m with
  | mk d q dims =>
    cases q <;> simp [advance, ne]
    all_goals repeat' split
    all_goals simp

private theorem continuation_data {m : Mode} {b : UInt8} (noEscape : m.quote ≠ .escaped) (high : 128 ≤ b.toNat) :
    ¬m.ends b ∧ m.consume b = m := by
  have ne {k : UInt8} (h : k.toNat < 128) : b ≠ k := by
    intro eq
    rw [eq] at high
    omega
  rcases m with ⟨d,q,dims⟩
  cases q <;> simp_all [Mode.ends, Mode.consume, Space, ne]

private theorem continueScalar (h : Suffix s i (c :: tail)) (m : Mode) (j : Nat)
    (positive : 0 < j) (limit : j ≤ c.utf8Size) :
    Read s (i+j) (advance m c) (i+c.utf8Size) (advance m c) := by
  by_cases more : j < c.utf8Size
  · have no := after_lead m (by omega : 1 < c.utf8Size)
    obtain ⟨admits,same⟩ := continuation_data no (interior h positive more)
    apply Read.step (h.bound more) admits
    rw [same, Nat.add_assoc]
    exact continueScalar h m (j+1) (by omega) more
  · have last : j = c.utf8Size := by omega
    subst j
    exact .here
termination_by c.utf8Size - j

theorem consume_scalar (h : Suffix s i (c :: tail)) (accepted : ¬ Ends m c) :
    Read s i m (i+c.utf8Size) (advance m c) := by
  apply Read.step h.inside (mt (ends_iff h).mp accepted)
  rw [consume_eq h]
  exact continueScalar h m 1 (by decide) c.utf8Size_pos

end ViveProofs.CoreSyntax.Unicode
