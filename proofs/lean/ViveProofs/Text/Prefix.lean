-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Cursor

/-! The numeric reader selects its radix by testing a string prefix.
    Lean's substring comparison tests the corresponding scalar prefix. -/
namespace ViveProofs.Text

/-- Append the scalar at a known prefix boundary. -/
theorem prefix_char {s : String} {c : Char} (pre : List Char) (ne : default ≠ c) :
    (∃ tail, s.toList = pre ++ tail) ∧ s.get ⟨width pre⟩ = c ↔
      ∃ tail, s.toList = pre ++ c :: tail := by
  have suffix {xs} (eq : s.toList = pre ++ xs) : Suffix s (width pre) xs :=
    ⟨pre,congrArg String.mk eq,rfl⟩
  constructor
  · rintro ⟨⟨tail,eq⟩,head⟩
    rw [(suffix eq).get] at head
    cases tail <;> simp_all
  · rintro ⟨tail,eq⟩
    exact ⟨⟨_,eq⟩,(suffix eq).char⟩

theorem front_iff (s : String) (c : Char) (ne : c ≠ default) :
    (s.front == c) ↔ s.toList.head? = some c := by
  rw [beq_iff_eq,List.head?_eq_some_iff]
  simpa [String.front] using prefix_char (s := s) [] (Ne.symm ne)

/-- Two leading scalars, each distinct from the sentinel returned by an
    out-of-bounds character read. -/
theorem leading_pair {s : String} {a b : Char} (first : default ≠ a) (second : default ≠ b) :
    s.front = a ∧ s.get ⟨a.utf8Size⟩ = b ↔ ∃ tail, s.toList = a::b::tail := by
  rw [←beq_iff_eq,front_iff s a (Ne.symm first),List.head?_eq_some_iff]
  simpa using prefix_char (s := s) [a] second

private theorem prefix_loop (h : Suffix s i (xs ++ tail)) (k : Suffix t j ys) (fit : width xs ≤ width ys) :
    String.substrEq.loop s t ⟨i⟩ ⟨j⟩ ⟨i + width xs⟩ ↔ ∃ rest, ys = xs ++ rest := by
  induction xs generalizing i j ys with
  | nil => rw [String.substrEq.loop.eq_1]; simp
  | cons x xs ih =>
    have up := width_pos (xs := x :: xs) (by simp)
    cases ys with
    | nil => rw [width_nil] at fit; omega
    | cons y ys =>
      simp only [List.cons_append] at h
      rw [String.substrEq.loop.eq_1, dif_pos (show i < i + width (x :: xs) by omega), h.char, k.char]
      simp only [Bool.and_eq_true, beq_iff_eq, List.cons_append, List.cons.injEq, shift_pos]
      by_cases eq : x = y
      · subst y
        have sz : width xs ≤ width ys := by simpa using fit
        rw [width_cons, ←Nat.add_assoc, ih h.tail k.tail sz]
        simp
      · simp [eq,Ne.symm eq]

private theorem eq_loop (h : Suffix s i (xs ++ tail)) (k : Suffix t j ys) (same : width xs = width ys) :
    String.substrEq.loop s t ⟨i⟩ ⟨j⟩ ⟨i + width xs⟩ ↔ xs = ys := by
  rw [prefix_loop h k (Nat.le_of_eq same)]
  constructor
  · rintro ⟨rest,rfl⟩
    rw [width_append] at same
    cases rest with
    | nil => simp
    | cons c cs => have := width_pos (xs := c :: cs) (by simp); omega
  · rintro rfl; exact ⟨[],by simp⟩

private theorem zero_add (p : String.Pos) : (0 : String.Pos) + p = p := by
  apply String.Pos.ext
  exact Nat.zero_add _

private theorem substring_next (s : String) (i j : Nat) :
    (⟨s,⟨i⟩,s.endPos⟩ : Substring).next ⟨j⟩ =
      if i+j = s.utf8ByteSize then ⟨j⟩ else ⟨(s.next ⟨i+j⟩).byteIdx-i⟩ := by
  change (if (⟨i+j⟩ : String.Pos) = s.endPos then ⟨j⟩ else
    (⟨(s.next ⟨i+j⟩).byteIdx-i⟩ : String.Pos)) = _
  simp [String.endPos]

private theorem Suffix.relative (h : Suffix s (i+j) cs) (n : Nat) :
    (⟨s,⟨i⟩,s.endPos⟩ : Substring).nextn n ⟨j⟩ = ⟨j + width (cs.take n)⟩ := by
  induction n generalizing j cs with
  | zero => simp [Substring.nextn]
  | succ n ih =>
    rw [Substring.nextn,substring_next]
    cases cs with
    | nil => rw [if_pos h.empty,ih h]; simp
    | cons c cs =>
      rw [if_neg (Nat.ne_of_lt h.inside),String.next,h.char,shift_pos]
      have tail : Suffix s (i+(j+c.utf8Size)) cs := by simpa [Nat.add_assoc] using h.tail
      rw [show i+j+c.utf8Size-i=j+c.utf8Size by omega,ih tail]
      simp [Nat.add_assoc]

theorem Suffix.taken (h : Suffix s i cs) (n : Nat) :
    s.toSubstring.nextn n ⟨i⟩ = ⟨i + width (cs.take n)⟩ :=
  (show Suffix s (0+i) cs by simpa using h).relative n

private theorem take (s : String) (n : Nat) :
    s.toSubstring.take n = {s.toSubstring with stopPos := ⟨width (s.toList.take n)⟩} := by
  unfold Substring.take
  change (⟨s, 0, 0 + s.toSubstring.nextn n ⟨0⟩⟩ : Substring) = _
  rw [Suffix.taken (Suffix.start s), zero_add, Nat.zero_add]
  rfl

/-- Comparing an aligned substring with a complete string tests the
    equality of the characters in the substring. -/
theorem Suffix.eq_window (h : Suffix s i (xs ++ rest)) (test : String) :
    ((⟨s, ⟨i⟩, ⟨i + width xs⟩⟩ : Substring) == test.toSubstring) ↔ xs = test.toList := by
  have fit : i + width xs ≤ s.utf8ByteSize := by rw [h.size, width_append]; omega
  change (decide (i + width xs - i = width test.toList) &&
    (decide (i + (i + width xs - i) ≤ s.utf8ByteSize) &&
     decide (0 + (i + width xs - i) ≤ width test.toList) &&
     String.substrEq.loop s test ⟨i⟩ ⟨0⟩ ⟨i + (i + width xs - i)⟩)) ↔ xs = test.toList
  rw [Nat.add_sub_cancel_left]
  by_cases same : width xs = width test.toList
  · have other : width xs ≤ width test.toList := Nat.le_of_eq same
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add, eq_loop h (Suffix.start test) same]
    exact ⟨fun a => a.2.2, fun a => ⟨same, ⟨fit, other⟩, a⟩⟩
  · have ne : xs ≠ test.toList := fun e => same (congrArg width e)
    simp only [Bool.and_eq_true, decide_eq_true_eq, same, ne, false_and]

private theorem starts_take (s pre : String) :
    s.startsWith pre ↔ s.toList.take pre.length = pre.toList := by
  have h : Suffix s 0 (s.toList.take pre.length ++ s.toList.drop pre.length) := by
    simpa using Suffix.start s
  rw [String.startsWith, take]
  have test := h.eq_window pre
  rw [Nat.zero_add] at test
  exact test

theorem startsWith_iff (s pre : String) : s.startsWith pre ↔ ∃ rest, s.toList = pre.toList ++ rest := by
  rw [starts_take]
  constructor
  · intro hit
    exact ⟨s.toList.drop pre.length, by rw [←hit, List.take_append_drop]⟩
  · rintro ⟨rest, h⟩
    rw [h]
    exact List.take_left

/-- The byte count of the prefix suffices even when the spellings use
    different UTF-8 widths. There is no need to take a substring first. -/
theorem isPrefixOf_eq (p s : String) : p.isPrefixOf s = s.startsWith p := by
  rw [Bool.eq_iff_iff,startsWith_iff]
  change (decide (0 + width p.toList ≤ width p.toList) &&
    decide (0 + width p.toList ≤ width s.toList) &&
    String.substrEq.loop p s ⟨0⟩ ⟨0⟩ ⟨0 + width p.toList⟩) ↔ _
  have full : Suffix p 0 (p.toList ++ []) := by simpa using Suffix.start p
  by_cases fit : width p.toList ≤ width s.toList
  · rw [Bool.and_eq_true,prefix_loop full (Suffix.start s) fit]
    simp only [Nat.zero_add,Bool.and_eq_true,decide_eq_true_eq,Nat.le_refl,fit,true_and]
  · simp only [Nat.zero_add,Bool.and_eq_true,decide_eq_true_eq,fit,and_false,false_and,false_iff]
    rintro ⟨rest,eq⟩
    rw [eq,width_append] at fit
    omega

private theorem leading (xs : List Char) (i e : String.Pos) :
    ∃ rest, xs = String.extract.go₂ xs i e ++ rest := by
  induction xs generalizing i with
  | nil => exact ⟨[],rfl⟩
  | cons c xs ih =>
    rw [String.extract.go₂]
    split
    · exact ⟨_,rfl⟩
    · obtain ⟨rest,h⟩ := ih (i+c)
      exact ⟨rest,congrArg (c :: ·) h⟩

/-- Extraction preserves a contiguous piece of the original text. -/
theorem extract_context (s : String) (b e : String.Pos) :
    ∃ pre post : String, s = pre ++ s.extract b e ++ post := by
  have inside (xs : List Char) (i : String.Pos) :
      ∃ u v, xs = u ++ String.extract.go₁ xs i b e ++ v := by
    induction xs generalizing i with
    | nil => exact ⟨[],[],rfl⟩
    | cons c xs ih =>
      rw [String.extract.go₁]
      split
      · obtain ⟨v,h⟩ := leading (c::xs) i e
        exact ⟨[],v,h⟩
      · obtain ⟨u,v,h⟩ := ih (i+c)
        exact ⟨c::u,v,congrArg (c :: ·) h⟩
  cases s with
  | mk xs =>
    rw [String.extract]
    split
    · exact ⟨"",⟨xs⟩,rfl⟩
    · obtain ⟨u,v,h⟩ := inside xs 0
      exact ⟨⟨u⟩,⟨v⟩,String.ext h⟩

/-- Comparing the extracted byte range recognizes exactly the character prefix. -/
theorem extractPrefix_iff (s p : String) :
    (s.extract 0 p.endPos == p) ↔ s.startsWith p := by
  rw [beq_iff_eq,startsWith_iff]
  constructor
  · intro eq
    rw [←eq]
    cases s with | mk xs =>
    unfold String.extract
    dsimp only
    split
    · exact ⟨_,rfl⟩
    · cases xs with
      | nil => exact ⟨[],rfl⟩
      | cons c xs => rw [String.extract.go₁]; exact leading _ _ _
  · rintro ⟨rest,eq⟩
    have h : Suffix s 0 (p.toList ++ rest) := eq ▸ Suffix.start s
    change s.extract ⟨0⟩ ⟨width p.toList⟩ = String.mk p.toList
    simpa only [Nat.zero_add] using h.extract

private theorem dropped (s : String) (n : Nat) :
    s.toSubstring.drop n = ⟨s,⟨width (s.data.take n)⟩,s.endPos⟩ := by
  change (⟨s,0 + s.toSubstring.nextn n ⟨0⟩,s.endPos⟩ : Substring) = _
  rw [(Suffix.start s).taken,zero_add,Nat.zero_add]; rfl

theorem drop_eq (s : String) (n : Nat) : (s.drop n).data = s.data.drop n := by
  have suffix : Suffix s (width (s.data.take n)) (s.data.drop n ++ []) := ⟨_,by simp,rfl⟩
  have stop : s.endPos = ⟨width (s.data.take n) + width (s.data.drop n)⟩ := by
    apply String.Pos.ext
    simpa [String.endPos] using suffix.size
  rw [String.drop,dropped,stop]
  exact congrArg String.data suffix.extract

private theorem Suffix.window (h : Suffix s i cs) (n : Nat) :
    ((⟨s,⟨i⟩,s.endPos⟩ : Substring).take n).toString = String.mk (cs.take n) := by
  have hit : Suffix s i (cs.take n ++ cs.drop n) := by simpa using h
  have start : Suffix s (i+0) cs := by simpa using h
  change s.extract ⟨i⟩ (⟨i⟩ + (⟨s,⟨i⟩,s.endPos⟩ : Substring).nextn n ⟨0⟩) = _
  rw [start.relative,Nat.zero_add]
  exact hit.extract

/-- Reading a character window does not require materializing the suffix. -/
theorem window_eq (s : String) (a b : Nat) :
    ((s.toSubstring.drop a).take b).toString = (s.drop a).take b := by
  have h : Suffix s (width (s.data.take a)) (s.data.drop a) := ⟨_,by simp,rfl⟩
  rw [dropped,h.window]
  let t := s.drop a
  change _ = ((⟨t,⟨0⟩,t.endPos⟩ : Substring).take b).toString
  rw [(Suffix.start t).window]
  change _ = String.mk (((s.drop a).data).take b)
  rw [drop_eq]

end ViveProofs.Text
