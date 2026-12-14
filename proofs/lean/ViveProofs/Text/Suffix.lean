-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import ViveProofs.Text.Prefix

/-! Searching and removing a suffix through Lean's byte cursor. The
    result counts Unicode scalars, including when the requested suffix
    length exceeds the number of characters. -/
namespace ViveProofs.Text

private theorem prev_after (xs : List Char) (i : Nat) :
    String.utf8PrevAux (xs ++ c :: cs) ⟨i⟩ ⟨i + width xs + c.utf8Size⟩ = ⟨i + width xs⟩ := by
  induction xs generalizing i with
  | nil => simp [String.utf8PrevAux]
  | cons a xs ih =>
    have pos := c.utf8Size_pos
    have ne : i + a.utf8Size ≠ i + width (a :: xs) + c.utf8Size := by rw [width_cons]; omega
    rw [List.cons_append, String.utf8PrevAux, shift_pos, if_neg (fun h => ne (String.Pos.mk.inj h)),
      width_cons, ← Nat.add_assoc, ih]

theorem Suffix.prev (h : Suffix s i (c :: cs)) : s.prev ⟨i + c.utf8Size⟩ = ⟨i⟩ := by
  obtain ⟨before, rfl, rfl⟩ := h
  have pos := c.utf8Size_pos
  have ne : (⟨width before + c.utf8Size⟩ : String.Pos) ≠ 0 := by
    intro e
    have eq : width before + c.utf8Size = 0 := String.Pos.mk.inj e
    omega
  rw [String.prev, if_neg ne]
  simpa using prev_after (c := c) (cs := cs) before 0

private theorem prev (s : String) (i : Nat) : s.toSubstring.prev ⟨i⟩ = s.prev ⟨i⟩ := by
  unfold Substring.prev String.toSubstring
  change (if (⟨0 + i⟩ : String.Pos) = 0 then ⟨i⟩ else s.prev ⟨0 + i⟩) = _
  rw [Nat.zero_add]
  split
  · rename_i zero
    rw [zero, String.prev, if_pos rfl]
  · rfl

theorem prevn {s : String} (chars : s.toList = xs ++ ys) (n : Nat) :
    s.toSubstring.prevn n ⟨width xs⟩ = ⟨width (xs.take (xs.length - n))⟩ := by
  induction n generalizing xs ys with
  | zero => simp [Substring.prevn]
  | succ n ih =>
    rw [Substring.prevn, prev]
    rcases List.eq_nil_or_concat xs with rfl | ⟨before, c, end_⟩
    · have zero : s.prev ⟨width []⟩ = ⟨width []⟩ := rfl
      rw [zero, ih chars]
      simp
    · rw [List.concat_eq_append] at end_
      subst xs
      rw [List.append_assoc, List.singleton_append] at chars
      have h : Suffix s (width before) (c :: ys) := ⟨before, congrArg String.mk chars, rfl⟩
      rw [width_append, width_cons, width_nil, Nat.add_zero, h.prev, ih chars]
      simp only [List.length_append, List.length_singleton, Nat.succ_sub_succ_eq_sub,
        List.take_append_of_le_length (Nat.sub_le ..)]

private theorem offset (s : String) (n : Nat) :
    (0 : String.Pos) + s.toSubstring.prevn n ⟨s.toSubstring.bsize⟩ =
      ⟨width (s.toList.take (s.length - n))⟩ := by
  have chars : s.toList = s.toList ++ [] := by simp
  change 0 + s.toSubstring.prevn n ⟨width s.toList⟩ = _
  rw [prevn chars]
  exact congrArg String.Pos.mk (Nat.zero_add _)

theorem dropRight (s : String) (n : Nat) :
    s.dropRight n = String.mk (s.toList.take (s.length - n)) := by
  change s.extract ⟨0⟩ (0 + s.toSubstring.prevn n ⟨s.toSubstring.bsize⟩) = _
  rw [offset]
  have h : Suffix s 0 (s.toList.take (s.length - n) ++ s.toList.drop (s.length - n)) := by
    simpa using Suffix.start s
  simpa using h.extract

theorem dropRight_of_append {s : String} (h : s.toList = before ++ after) :
    s.dropRight after.length = String.mk before := by
  rw [dropRight]
  change String.mk (s.toList.take (s.toList.length - after.length)) = _
  rw [h]
  simp

private theorem right_window (s : String) (n : Nat) :
    s.toSubstring.takeRight n =
      ⟨s, ⟨width (s.toList.take (s.length - n))⟩, s.endPos⟩ := by
  change (⟨s, 0 + s.toSubstring.prevn n ⟨s.toSubstring.bsize⟩, s.endPos⟩ : Substring) = _
  rw [offset]

private theorem suffix_drop (s : String) (k : Nat) :
    Suffix s (width (s.toList.take k)) (s.toList.drop k ++ []) := by
  refine ⟨s.toList.take k, ?_, rfl⟩
  simp

theorem takeRight (s : String) (n : Nat) :
    s.takeRight n = String.mk (s.toList.drop (s.length - n)) := by
  have h := suffix_drop s (s.length - n)
  have siz := h.size
  rw [List.append_nil] at siz
  rw [String.takeRight, right_window, Substring.toString, String.endPos, siz, h.extract]

private theorem ends_drop (s post : String) :
    s.endsWith post ↔ s.toList.drop (s.length - post.length) = post.toList := by
  have h := suffix_drop s (s.length - post.length)
  have siz := h.size
  rw [List.append_nil] at siz
  rw [String.endsWith, right_window, String.endPos, siz, h.eq_window]

theorem endsWith_iff (s post : String) :
    s.endsWith post ↔ ∃ before, s.toList = before ++ post.toList := by
  rw [ends_drop]
  constructor
  · intro hit
    exact ⟨s.toList.take (s.length - post.length), by rw [← hit, List.take_append_drop]⟩
  · rintro ⟨before, h⟩
    change s.toList.drop (s.toList.length - post.toList.length) = _
    rw [h]
    simp

theorem endsWith_dropRight (s post : String) :
    s.endsWith post ↔ s.toList = (s.dropRight post.length).toList ++ post.toList := by
  rw [endsWith_iff]
  constructor
  · rintro ⟨before, h⟩
    have e : s.dropRight post.length = String.mk before := dropRight_of_append h
    rw [e]
    exact h
  · exact fun h => ⟨_,h⟩

def Enclosed (pre : String) (close : Char) (word body : String) :=
  word.toList = pre.toList ++ body.toList ++ [close]

theorem enclosed_iff (word pre : String) (close : Char) (distinct : pre.toList.getLast? ≠ some close) :
    (word.startsWith pre && word.endsWith (String.mk [close])) ↔ ∃ body, Enclosed pre close word body := by
  rw [Bool.and_eq_true_iff,startsWith_iff,endsWith_iff]
  constructor
  · rintro ⟨⟨tail,s⟩,⟨before,e⟩⟩
    have last := congrArg List.getLast? (s.symm.trans e)
    rcases List.eq_nil_or_concat tail with rfl | ⟨chars,c,rfl⟩
    · exact (distinct (by simpa using last)).elim
    · have eq : c = close := by simpa [List.concat_eq_append,←List.append_assoc] using last
      exact ⟨String.mk chars,by simpa [Enclosed,eq,List.concat_eq_append,List.append_assoc] using s⟩
  · rintro ⟨body,s⟩
    exact ⟨⟨body.toList ++ [close],by simpa [Enclosed,List.append_assoc] using s⟩,
      ⟨pre.toList ++ body.toList,s⟩⟩

theorem Enclosed.inside (h : Enclosed pre close word body) : (word.drop pre.length).dropRight 1 = body := by
  have tail : (word.drop pre.length).toList = body.toList ++ [close] := by
    change (word.drop pre.length).data = _
    rw [drop_eq]
    change word.toList.drop pre.toList.length = _
    rw [h,List.append_assoc,List.drop_left]
  exact dropRight_of_append tail

theorem lastChar (word : String) : word.back = word.toList.getLast?.getD default := by
  cases e : word.toList.getLast? with
  | none =>
    have h : word = "" := congrArg String.mk (List.getLast?_eq_none_iff.mp e)
    rw [h]
    rfl
  | some c =>
    obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp e
    have h : Text.Suffix word (Text.width xs) [c] := ⟨xs,congrArg String.mk eq,rfl⟩
    rw [String.back,String.endPos,←h.tail.empty,h.prev,h.get]
    rfl

open Vive.Identifier (inside)

theorem delimiters {s : String} (eq : s.toList = c :: (xs ++ [z])) :
    s.front = c ∧ 2 ≤ s.length ∧ s.back = z ∧ inside s = String.mk xs := by
  have start := Suffix.start s
  rw [eq] at start
  refine ⟨start.char,?_,?_,?_⟩
  · change 2 ≤ s.toList.length
    rw [eq]; simp
  · rw [lastChar,List.getLast?_eq_some_iff.mpr ⟨c :: xs,eq⟩]; rfl
  · have suffix : Suffix s (width (c::xs)) [z] := ⟨c :: xs,congrArg String.mk eq,rfl⟩
    have next : (s.next 0).byteIdx = c.utf8Size := by simpa using start.next
    rw [inside,String.endPos,←suffix.tail.empty,suffix.prev,width_cons,←next]
    exact start.next_tail.extract

theorem enclosed (s : String) (size : 2 ≤ s.length) :
    s = String.singleton s.front ++ inside s ++ String.singleton s.back := by
  change 2 ≤ s.toList.length at size
  cases seq : s.toList with
  | nil => rw [seq] at size; cases size
  | cons c cs =>
    rcases List.eq_nil_or_concat cs with rfl | ⟨xs,z,rfl⟩
    · rw [seq] at size; contradiction
    · rw [List.concat_eq_append] at seq
      obtain ⟨first,_,last,body⟩ := delimiters seq
      rw [first,last,body]
      exact congrArg String.mk seq

theorem inside_eq (s : String) : inside s = (s.drop 1).dropRight 1 := by
  by_cases size : 2 ≤ s.length
  · exact (show Enclosed (String.singleton s.front) s.back s (inside s) from
      congrArg String.toList (enclosed s size)).inside.symm
  have start := Suffix.start s
  match seq : s.toList with
  | [] => rw [show s = "" from congrArg String.mk seq]; rfl
  | [c] =>
    rw [seq] at start
    have eq : s.drop 1 = "" := String.ext ((drop_eq s 1).trans (congrArg (List.drop 1) seq))
    rw [inside,String.endPos,←start.tail.empty,start.prev,eq]
    simp [String.extract]; rfl
  | _::_::_ => change ¬2 ≤ s.toList.length at size; rw [seq] at size; simp at size

end ViveProofs.Text
