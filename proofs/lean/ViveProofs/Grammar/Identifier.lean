-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import ViveProofs.Text.Cursor

namespace ViveProofs.Grammar.Lexical

/-- An ASCII letter or underscore starts an ordinary identifier. -/
def Initial (c : Char) : Prop :=
  ('A' ≤ c ∧ c ≤ 'Z') ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ c = '_'

/-- Physical names may additionally contain a hyphen after the first character. -/
def Subsequent (c : Char) (allowHyphen : Bool) : Prop :=
  Initial c ∨ ('0' ≤ c ∧ c ≤ '9') ∨ (allowHyphen = true ∧ c = '-')

/-- S-LEX-001 identifier spelling, before the reserved-word check. -/
def Name (text : String) (allowHyphen := false) : Prop :=
  match text.toList with
  | [] => False
  | c :: cs => Initial c ∧ ∀ x ∈ cs, Subsequent x allowHyphen

theorem Name.excludes {s : String} (h : Name s hyphen) (invalid : ¬ Subsequent c hyphen) : c ∉ s.toList := by
  unfold Name at h
  split at h
  · contradiction
  · rename_i first rest eq
    rw [eq]
    intro mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact invalid (.inl h.1)
    · exact invalid (h.2 _ later)

theorem initial_iff (c : Char) : (c.isAlpha || c == '_') = true ↔ Initial c := by
  simp only [Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Initial]
  rw [or_assoc]
  rfl

theorem subsequent_iff (c : Char) (h : Bool) :
    (c.isAlphanum || c == '_' || (h && c == '-')) = true ↔ Subsequent c h := by
  simp only [Char.isAlphanum, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Subsequent, ← initial_iff]
  have digit : c.isDigit = true ↔ ('0' ≤ c ∧ c ≤ '9') := by
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  rw [digit]
  simp only [or_left_comm, or_comm, or_assoc]

theorem name_iff (text : String) (allowHyphen := false) :
    Vive.Identifier.valid text allowHyphen = true ↔ Name text allowHyphen := by
  rcases text with ⟨_ | ⟨c, cs⟩⟩
  · simp [Vive.Identifier.valid, String.isEmpty, String.endPos, String.utf8ByteSize,
      String.utf8ByteSize.go, Name, String.toList]
  · let s := String.mk (c :: cs)
    have suffix : Text.Suffix s 0 (c :: cs) := Text.Suffix.start s
    change Vive.Identifier.valid s allowHyphen = true ↔ Initial c ∧ ∀ x ∈ cs, Subsequent x allowHyphen
    have first : s.front = c := suffix.char
    have tail : Text.Suffix s (s.next 0).byteIdx cs := suffix.next_tail
    have full : (!s.isEmpty) = true := by simp [String.isEmpty, suffix.not_end.symm]
    simp only [Vive.Identifier.valid, first, suffix.drop_one, full, Bool.true_and, Bool.and_eq_true, initial_iff,
      Substring.all, Substring.any, Bool.not_eq_true', tail.all, subsequent_iff]

end ViveProofs.Grammar.Lexical
