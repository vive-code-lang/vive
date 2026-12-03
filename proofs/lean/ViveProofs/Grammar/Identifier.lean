-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier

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

private theorem initial (c : Char) : (c.isAlpha || c == '_') = true ↔ Initial c := by
  simp only [Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Initial]
  rw [or_assoc]
  rfl

private theorem subsequent (c : Char) (h : Bool) :
    (c.isAlphanum || c == '_' || (h && c == '-')) = true ↔ Subsequent c h := by
  simp only [Char.isAlphanum, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Subsequent, ← initial]
  have digit : c.isDigit = true ↔ ('0' ≤ c ∧ c ≤ '9') := by
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  rw [digit]
  simp only [or_left_comm, or_comm, or_assoc]

/-- Relate the production UTF-8 cursor to a suffix of Unicode scalars. -/
private structure Suffix (s : String) (i : String.Pos) (cs : List Char) : Prop where
  bytes : s.utf8ByteSize = i.byteIdx + String.utf8ByteSize.go cs
  get : ∀ j : String.Pos, i.byteIdx ≤ j.byteIdx → s.get j = String.utf8GetAux cs i j

private theorem Suffix.first (h : Suffix s i (c :: cs)) : s.get i = c := by
  rw [h.get i (Nat.le_refl _)]
  simp [String.utf8GetAux]

private theorem Suffix.inside (h : Suffix s i (c :: cs)) : i < s.endPos := by
  change i.byteIdx < s.utf8ByteSize
  rw [h.bytes, String.utf8ByteSize.go]
  have := c.utf8Size_pos
  omega

private theorem Suffix.tail (h : Suffix s i (c :: cs)) : Suffix s (s.next i) cs := by
  rw [String.next, h.first]
  constructor
  · change s.utf8ByteSize = (i.byteIdx + c.utf8Size) + _
    rw [h.bytes, String.utf8ByteSize.go]
    omega
  · intro j hj
    change i.byteIdx + c.utf8Size ≤ j.byteIdx at hj
    have pos := c.utf8Size_pos
    have ne : i ≠ j := fun eq => by subst j; omega
    rw [h.get j (by omega), String.utf8GetAux, if_neg ne]

private theorem Suffix.all (h : Suffix s i cs) (p : Char → Bool) :
    s.anyAux s.endPos (fun c => !p c) i = false ↔ ∀ c ∈ cs, p c = true := by
  induction cs generalizing i with
  | nil =>
    have last : ¬ i < s.endPos := by
      change ¬ i.byteIdx < s.utf8ByteSize
      simp [h.bytes, String.utf8ByteSize.go]
    rw [String.anyAux.eq_1, dif_neg last]
    simp
  | cons c cs ih =>
    rw [String.anyAux.eq_1, dif_pos h.inside, h.first]
    simp [ih h.tail]

theorem name_iff (text : String) (allowHyphen := false) :
    Vive.Identifier.valid text allowHyphen = true ↔ Name text allowHyphen := by
  rcases text with ⟨_ | ⟨c, cs⟩⟩
  · simp [Vive.Identifier.valid, String.isEmpty, String.endPos, String.utf8ByteSize,
      String.utf8ByteSize.go, Name, String.toList]
  · let s := String.mk (c :: cs)
    have suffix : Suffix s 0 (c :: cs) := ⟨by simp [s, String.utf8ByteSize], fun _ _ => rfl⟩
    have ne : (0 : String.Pos) ≠ s.endPos := by
      have h := suffix.inside
      change 0 < s.endPos.byteIdx at h
      intro e
      rw [← e] at h
      contradiction
    have after : s.toSubstring.drop 1 = ⟨s, s.next 0, s.endPos⟩ := by
      simp only [Substring.drop, String.toSubstring, Substring.nextn, Substring.next]
      change {str := s, startPos := 0 + (if (0 : String.Pos) = s.endPos then 0 else s.next 0), stopPos := s.endPos : Substring} = _
      rw [if_neg ne]
      congr 1
      apply String.Pos.ext
      exact Nat.zero_add _
    change Vive.Identifier.valid s allowHyphen = true ↔ Initial c ∧ ∀ x ∈ cs, Subsequent x allowHyphen
    have first : s.front = c := suffix.first
    have full : (!s.isEmpty) = true := by simp [String.isEmpty, ne.symm]
    simp only [Vive.Identifier.valid, first, after, full, Bool.true_and, Bool.and_eq_true, initial,
      Substring.all, Substring.any, Bool.not_eq_true', suffix.tail.all, subsequent]

end ViveProofs.Grammar.Lexical
