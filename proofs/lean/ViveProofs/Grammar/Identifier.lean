-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import ViveProofs.Text.Scan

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

theorem Name.initial (h : Name s hyphen) : Initial s.front := by
  rcases s with ⟨_ | ⟨c,cs⟩⟩
  · exact h.elim
  · exact h.1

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

private theorem Initial.width (head : Initial c) : c.utf8Size = 1 := by
  have small : c.val ≤ 127 := by
    rcases head with ⟨_,h⟩ | ⟨_,h⟩ | rfl
    · exact UInt32.le_trans h (by decide)
    · exact UInt32.le_trans h (by decide)
    · decide
  simp [Char.utf8Size,small]

private theorem after_head (suffix : Text.Suffix s i (c :: cs)) :
    Vive.Identifier.prefixEnd? s hyphen i =
      if c.isAlpha || c == '_' then some (Vive.Text.scan s
        (fun x => x.isAlphanum || x == '_' || (hyphen && x == '-')) (i+c.utf8Size)) else none := by
  have live : ¬s.atEnd ⟨i⟩ := by simp [String.atEnd,suffix.inside]
  have head : s.get' ⟨i⟩ live = c := suffix.char
  simp only [Vive.Identifier.prefixEnd?, dif_neg live, head]
  split
  · rename_i ok
    rw [((initial_iff _).mp ok).width]
    rfl
  · rfl

theorem name_at (suffix : Text.Suffix s i chars) :
    (Vive.Identifier.prefixEnd? s hyphen i).any (· == s.utf8ByteSize) ↔
      Name (String.mk chars) hyphen := by
  cases chars with
  | nil => simp [Vive.Identifier.prefixEnd?,String.atEnd,suffix.empty,Name]
  | cons c cs =>
    change _ ↔ Initial c ∧ ∀ x ∈ cs, Subsequent x hyphen
    rw [after_head suffix]
    split
    · next ok =>
      simp only [Option.any,beq_iff_eq,suffix.tail.scan_all,subsequent_iff,(initial_iff _).mp ok,true_and]
    · next bad => simp [mt (initial_iff _).mpr bad]

theorem name_iff (text : String) (allowHyphen := false) :
    Vive.Identifier.valid text allowHyphen = true ↔ Name text allowHyphen :=
  name_at (Text.Suffix.start text)

theorem prefix_name (suffix : Text.Suffix s start chars)
    (found : Vive.Identifier.prefixEnd? s hyphen start = some stop) :
    ∃ head tail, chars = head ++ tail ∧ stop = start + Text.width head ∧
      Name (String.mk head) hyphen := by
  cases chars with
  | nil => simp [Vive.Identifier.prefixEnd?,String.atEnd,suffix.empty] at found
  | cons c cs =>
    let p := fun x : Char => x.isAlphanum || x == '_' || (hyphen && x == '-')
    rw [after_head suffix] at found
    split at found
    · next ok =>
      refine ⟨c :: cs.takeWhile p,cs.dropWhile p,?_,?_,(initial_iff _).mp ok,?_⟩
      · simp
      · rw [←Option.some.inj found,suffix.tail.scan,Text.width_cons,Nat.add_assoc]
      · intro x mem
        have accepted : p x = true := List.all_eq_true.mp List.all_takeWhile x mem
        exact (subsequent_iff _ _).mp accepted
    · contradiction

end ViveProofs.Grammar.Lexical
