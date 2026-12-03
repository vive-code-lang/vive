-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Window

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

private theorem loop (src : Substring) (a : Suffix src.str i (xs ++ extra)) (limit : src.stopPos.byteIdx = i + width xs)
    (b : Suffix t j ys) :
    Substring.commonPrefix.loop src t.toSubstring ⟨i⟩ ⟨j⟩ = ⟨i+shared xs ys⟩ := by
  induction xs generalizing i j ys with
  | nil =>
    rw [Substring.commonPrefix.loop.eq_1,dif_neg]
    · simp [shared]
    · rintro ⟨h,_⟩
      change i < src.stopPos.byteIdx at h
      simp [limit] at h
  | cons c cs ih =>
    cases ys with
    | nil =>
      rw [Substring.commonPrefix.loop.eq_1,dif_neg]
      · simp [shared]
      · rintro ⟨_,h⟩
        change j < t.utf8ByteSize at h
        simp [b.empty] at h
    | cons d ds =>
      have inside : i < src.stopPos.byteIdx := by rw [limit]; exact Nat.lt_add_of_pos_right (width_pos (by simp))
      rw [Substring.commonPrefix.loop.eq_1,dif_pos ⟨inside,b.inside⟩]
      have get' : t.toSubstring.str.get ⟨j⟩ = d := b.char
      rw [a.char,get']
      by_cases same : c = d
      · cases same
        rw [if_pos (beq_self_eq_true _)]
        have move' : t.toSubstring.str.next ⟨j⟩ = _ := move b
        have bound : src.stopPos.byteIdx = i + c.utf8Size + width cs := by simp [limit,Nat.add_assoc]
        rw [move a,move',ih a.tail bound b.tail]
        simp [shared,Nat.add_assoc]
      · simp [shared,same]

theorem Suffix.dropPrefix_window {tail : Substring} (h : Suffix s i (xs ++ extra)) (pre : String) :
    (window s i xs).dropPrefix? pre.toSubstring = some tail ↔
      ∃ more, xs = pre.toList ++ more ∧ tail = window s (i + width pre.toList) more := by
  let src := window s i xs
  have pos := loop src (xs := xs) h rfl (Suffix.start pre)
  have end_ : (src.commonPrefix pre.toSubstring).stopPos = ⟨i+shared xs pre.toList⟩ := pos
  have size : (src.commonPrefix pre.toSubstring).bsize = shared xs pre.toList := by
    change (src.commonPrefix pre.toSubstring).stopPos.byteIdx - i = _
    rw [end_]; exact Nat.add_sub_cancel_left ..
  have sz : pre.toSubstring.bsize = width pre.toList := rfl
  change src.dropPrefix? pre.toSubstring = some tail ↔ _
  rw [Substring.dropPrefix?,size,sz,end_]
  constructor
  · intro yes
    split at yes
    · rename_i full
      obtain ⟨more,eq⟩ := (shared_iff ..).mp full
      refine ⟨more,eq,?_⟩
      rw [full] at yes
      rw [←Option.some.inj yes]
      simp [src,window,eq,Nat.add_assoc]
    · cases yes
  · rintro ⟨more,eq,rfl⟩
    rw [(shared_iff ..).mpr ⟨more,eq⟩,if_pos rfl]
    simp [src,window,eq,Nat.add_assoc]

/-- Prefix removal uses scalar spelling and returns the complete suffix,
    including for empty prefixes and multibyte delimiters. -/
theorem dropPrefix_iff (s pre rest : String) :
    (s.dropPrefix? pre).map Substring.toString = some rest ↔ s = pre ++ rest := by
  have h : Suffix s 0 (s.toList ++ []) := by simpa using Suffix.start s
  have sub : window s 0 s.toList = s.toSubstring := by
    unfold window String.toSubstring; rw [Nat.zero_add]; rfl
  have spelling {tail : List Char} (eq : s.toList = pre.toList ++ tail) :
      (window s (0+width pre.toList) tail).toString = String.mk tail := by
    rw [eq,List.append_assoc] at h
    exact h.advance.window_string
  rw [String.dropPrefix?,←sub]
  constructor
  · intro yes
    cases q : (window s 0 s.toList).dropPrefix? pre.toSubstring with
    | none => rw [q] at yes; cases yes
    | some win =>
      obtain ⟨more,eq,rfl⟩ := (h.dropPrefix_window pre).mp q
      rw [q,Option.map,spelling eq] at yes
      rw [←Option.some.inj yes]
      exact congrArg String.mk eq
  · intro e
    have eq : s.toList = pre.toList ++ rest.toList := congrArg String.toList e
    rw [(h.dropPrefix_window pre).mpr ⟨_,eq,rfl⟩,Option.map,spelling eq]; rfl

end ViveProofs.Text
