-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Cursor

namespace ViveProofs.Text

private def shared : List Char → List Char → Nat
  | a::as,b::bs => if a = b then a.utf8Size + shared as bs else 0
  | _,_ => 0

private theorem move (h : Suffix s i (c :: cs)) : s.next ⟨i⟩ = ⟨i+c.utf8Size⟩ := by
  rw [String.next,h.char]
  rfl

private theorem shared_iff (xs ys : List Char) :
    shared xs ys = width ys ↔ ∃ rest, xs = ys ++ rest := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp [shared]
  | cons y ys ih =>
    have positive := width_pos (xs := y::ys) (by simp)
    rw [width_cons] at positive
    cases xs with
    | nil => simp [shared]; omega
    | cons x xs =>
      by_cases same : x = y
      · subst x
        simp [shared,ih]
      · simp [shared,same]; omega

private theorem loop (a : Suffix s i xs) (b : Suffix t j ys) :
    Substring.commonPrefix.loop s.toSubstring t.toSubstring ⟨i⟩ ⟨j⟩ = ⟨i+shared xs ys⟩ := by
  induction xs generalizing i j ys with
  | nil =>
    rw [Substring.commonPrefix.loop.eq_1,dif_neg]
    · simp [shared]
    · rintro ⟨h,_⟩
      change i < s.utf8ByteSize at h
      simp [a.empty] at h
  | cons c cs ih =>
    cases ys with
    | nil =>
      rw [Substring.commonPrefix.loop.eq_1,dif_neg]
      · simp [shared]
      · rintro ⟨_,h⟩
        change j < t.utf8ByteSize at h
        simp [b.empty] at h
    | cons d ds =>
      rw [Substring.commonPrefix.loop.eq_1,dif_pos ⟨a.inside,b.inside⟩]
      have get : s.toSubstring.str.get ⟨i⟩ = c := a.char
      have get' : t.toSubstring.str.get ⟨j⟩ = d := b.char
      rw [get,get']
      by_cases same : c = d
      · cases same
        rw [if_pos (beq_self_eq_true _)]
        have move' : t.toSubstring.str.next ⟨j⟩ = _ := move b
        have move_ : s.toSubstring.str.next ⟨i⟩ = _ := move a
        rw [move_,move',ih a.tail b.tail]
        simp [shared,Nat.add_assoc]
      · simp [shared,same]

private theorem exact_prefix (s pre : String) :
    (s.toSubstring.commonPrefix pre.toSubstring).bsize = pre.toSubstring.bsize ↔
      ∃ rest, s.toList = pre.toList ++ rest := by
  have h := loop (Suffix.start s) (Suffix.start pre)
  change (Substring.commonPrefix.loop s.toSubstring pre.toSubstring ⟨0⟩ ⟨0⟩).byteIdx - 0 = pre.utf8ByteSize - 0 ↔ _
  rw [h]
  have sz := (Suffix.start pre).size
  simpa [sz] using shared_iff s.toList pre.toList

private theorem after {s pre : String} (prefix_ : s.toList = pre.toList ++ cs) :
    (s.dropPrefix? pre).map Substring.toString = some (String.mk cs) := by
  have full := (exact_prefix s pre).mpr ⟨cs,prefix_⟩
  have start : Suffix s (width pre.toList) cs := ⟨pre.toList,congrArg String.mk prefix_,rfl⟩
  have last := Suffix.extract (s := s) (i := width pre.toList) (xs := cs) (ys := []) (by simpa using start)
  have pos := loop (Suffix.start s) (Suffix.start pre)
  rw [(shared_iff ..).mpr ⟨cs,prefix_⟩] at pos
  rw [String.dropPrefix?,Substring.dropPrefix?,if_pos full]
  change some (s.extract (Substring.commonPrefix.loop s.toSubstring pre.toSubstring ⟨0⟩ ⟨0⟩) ⟨s.utf8ByteSize⟩) = _
  simp only [pos,Nat.zero_add,start.size,last]

/-- Prefix removal uses scalar spelling and returns the complete suffix,
    including for empty prefixes and multibyte delimiters. -/
theorem dropPrefix_iff (s pre rest : String) :
    (s.dropPrefix? pre).map Substring.toString = some rest ↔ s = pre ++ rest := by
  constructor
  · intro passed
    have full : (s.toSubstring.commonPrefix pre.toSubstring).bsize = pre.toSubstring.bsize := by
      by_cases h : (s.toSubstring.commonPrefix pre.toSubstring).bsize = pre.toSubstring.bsize
      · exact h
      · simp [String.dropPrefix?,Substring.dropPrefix?,h] at passed
    obtain ⟨tail,eq⟩ := (exact_prefix s pre).mp full
    have := Option.some.inj ((after eq).symm.trans passed)
    rw [←this]
    exact congrArg String.mk eq
  · intro eq
    exact after (congrArg String.toList eq)

end ViveProofs.Text
