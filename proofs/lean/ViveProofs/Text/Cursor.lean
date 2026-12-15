-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Extract

/-! Relate a byte cursor in the original string to the unconsumed
    sequence of Unicode scalars. Character boundaries are preserved when
    skipping a scalar or extracting a span between two such boundaries. -/
namespace ViveProofs.Text

/-- Encoded byte width of a list of Unicode scalars. -/
def width (cs : List Char) := String.utf8ByteSize.go cs

@[simp] theorem width_nil : width [] = 0 := rfl

@[simp] theorem width_cons : width (c :: cs) = c.utf8Size + width cs := by
  simp [width, String.utf8ByteSize.go, Nat.add_comm]

@[simp] theorem width_append (xs ys : List Char) : width (xs ++ ys) = width xs + width ys := by
  induction xs <;> simp [*, Nat.add_assoc]

theorem width_pos (h : xs ≠ []) : 0 < width xs := by
  cases xs with
  | nil => contradiction
  | cons c cs => rw [width_cons]; have := c.utf8Size_pos; omega

@[simp] theorem shift_pos (p : Nat) (c : Char) :
    (⟨p⟩ : String.Pos) + c = ⟨p + c.utf8Size⟩ := rfl

/-- The byte offset is exactly the width of the preceding scalars. -/
def Suffix (s : String) (i : Nat) (rest : List Char) : Prop :=
  ∃ before, s = String.mk (before ++ rest) ∧ i = width before

theorem Suffix.start (s : String) : Suffix s 0 s.toList :=
  ⟨[], rfl, rfl⟩

theorem Suffix.size (h : Suffix s i cs) : s.utf8ByteSize = i + width cs := by
  obtain ⟨_, rfl, rfl⟩ := h
  exact width_append ..

theorem Suffix.inside (h : Suffix s i (c :: cs)) : i < s.utf8ByteSize := by
  rw [h.size, width_cons]
  have := c.utf8Size_pos
  omega

theorem Suffix.empty (h : Suffix s i []) : i = s.utf8ByteSize := by
  simp [h.size]

theorem Suffix.advance (h : Suffix s i (taken ++ rest)) : Suffix s (i + width taken) rest := by
  obtain ⟨before, rfl, rfl⟩ := h
  exact ⟨before ++ taken, by simp, by simp⟩

theorem Suffix.tail (h : Suffix s i (c :: cs)) : Suffix s (i + c.utf8Size) cs := by
  simpa using Suffix.advance (taken := [c]) h

private theorem get_after (xs : List Char) (pos : Nat) :
    String.utf8GetAux (xs ++ cs) ⟨pos⟩ ⟨pos + width xs⟩ = cs.head?.getD default := by
  induction xs generalizing pos with
  | nil => cases cs <;> simp [String.utf8GetAux]
  | cons a xs ih =>
    have ne : pos ≠ pos + width (a :: xs) := by
      have h := width_pos (xs := a :: xs) (by simp)
      omega
    rw [List.cons_append, String.utf8GetAux, if_neg (fun h => ne (String.Pos.mk.inj h)),
      shift_pos, width_cons, ← Nat.add_assoc, ih]

theorem Suffix.get (h : Suffix s i cs) : s.get ⟨i⟩ = cs.head?.getD default := by
  obtain ⟨before, rfl, rfl⟩ := h
  change String.utf8GetAux _ ⟨0⟩ _ = cs.head?.getD default
  simpa using get_after (cs := cs) before 0

theorem Suffix.char (h : Suffix s i (c :: cs)) : s.get ⟨i⟩ = c := h.get

theorem Suffix.next (h : Suffix s i (c :: cs)) : (s.next ⟨i⟩).byteIdx = i + c.utf8Size := by
  simp only [String.next, h.char, shift_pos]

theorem Suffix.next_tail (h : Suffix s i (c :: cs)) : Suffix s (s.next ⟨i⟩).byteIdx cs := by
  rw [h.next]
  exact h.tail

def window (s : String) (i : Nat) (xs : List Char) : Substring := ⟨s,⟨i⟩,⟨i + width xs⟩⟩

theorem Suffix.any_window (h : Suffix s i (part ++ rest)) (p : Char → Bool) :
    (window s i part).any p = part.any p := by
  change String.anyAux s ⟨i+width part⟩ p ⟨i⟩ = _
  induction part generalizing i with
  | nil =>
    rw [String.anyAux.eq_1,dif_neg (by change ¬ i < i+width [];simp)]
    rfl
  | cons c cs ih =>
    have live : (⟨i⟩ : String.Pos) < ⟨i+width (c::cs)⟩ := by
      change i < i + width (c::cs); have := c.utf8Size_pos; simp; omega
    rw [String.anyAux.eq_1,dif_pos live,h.char]
    have next : s.next ⟨i⟩ = ⟨i + c.utf8Size⟩ := congrArg String.Pos.mk h.next
    dsimp only; rw [next]
    simp only [width_cons,←Nat.add_assoc,ih h.tail,List.any_cons]
    cases p c <;> rfl

theorem Suffix.any {i : String.Pos} (h : Suffix s i.byteIdx cs) (p : Char → Bool) :
    s.anyAux s.endPos p i = cs.any p := by
  have complete : Suffix s i.byteIdx (cs ++ []) := by simpa using h
  simpa only [window,Substring.any,←h.size] using complete.any_window p

theorem Suffix.all {i : String.Pos} (h : Suffix s i.byteIdx cs) (p : Char → Bool) :
    s.anyAux s.endPos (fun c => !p c) i = false ↔ ∀ c ∈ cs, p c = true := by
  rw [h.any]
  simp

theorem any_iff (s : String) (p : Char → Bool) :
    s.any p = true ↔ ∃ c ∈ s.toList, p c := by
  rw [String.any,Suffix.any (i := 0) (Suffix.start s),List.any_eq_true]

theorem contains_iff (s : String) (ch : Char) : s.contains ch = true ↔ ch ∈ s.toList := by
  rw [String.contains,any_iff]
  simp

theorem contains_false (s : String) (c : Char) : s.contains c = false ↔ c ∉ s.toList := by
  rw [←Bool.not_eq_true,contains_iff]

private theorem extract_after (before xs ys : List Char) (pos pad : Nat) (past : pad = 0 ∨ ys = []) :
    String.extract.go₁ (before ++ (xs ++ ys)) ⟨pos⟩ ⟨pos + width before⟩
      ⟨pos + width before + width xs + pad⟩ = xs := by
  induction before generalizing pos with
  | nil =>
    simp only [width_nil, List.nil_append, Nat.add_zero]
    have e : String.extract.go₁ (xs ++ ys) ⟨pos⟩ ⟨pos⟩ ⟨pos + width xs + pad⟩ =
        String.extract.go₂ (xs ++ ys) ⟨pos⟩ ⟨pos + width xs + pad⟩ := by
      cases xs ++ ys <;> simp [String.extract.go₁, String.extract.go₂]
    exact e.trans (Vive.Text.extractPrefix xs ys pos pad past)
  | cons a as ih =>
    have ne : pos ≠ pos + width (a :: as) := by
      have h := width_pos (xs := a :: as) (by simp)
      omega
    rw [List.cons_append, String.extract.go₁, if_neg (fun h => ne (String.Pos.mk.inj h)),
      shift_pos, width_cons, ← Nat.add_assoc pos, ih]

/-- At EOF a cursor can have advanced past the final character.
    Extracting to that position still returns the exact suffix. -/
theorem Suffix.extract_pad (h : Suffix s i (xs ++ ys)) (past : pad = 0 ∨ ys = []) :
    s.extract ⟨i⟩ ⟨i + width xs + pad⟩ = String.mk xs := by
  obtain ⟨before, rfl, rfl⟩ := h
  unfold String.extract
  dsimp only
  split
  · by_cases empty : xs = []
    · rw [empty]
    · have := width_pos empty
      omega
  · congr 1
    simpa using extract_after before xs ys 0 pad past

theorem Suffix.extract (h : Suffix s i (xs ++ ys)) :
    s.extract ⟨i⟩ ⟨i + width xs⟩ = String.mk xs := h.extract_pad (pad := 0) (.inl rfl)

theorem Suffix.extract_rest (h : Suffix s i xs) : s.extract ⟨i⟩ s.endPos = String.mk xs := by
  have full : Suffix s i (xs ++ []) := by simpa
  simpa only [String.endPos,h.size] using full.extract

/-- First byte of a scalar in its UTF-8 encoding. -/
def lead (c : Char) : UInt8 :=
  (String.utf8EncodeChar c)[0]'(by simp [c.utf8Size_pos])

abbrev utf8 (xs : List Char) := xs.flatMap String.utf8EncodeChar

theorem encoded_length (xs : List Char) : (utf8 xs).length = width xs := String.size_toUTF8 (String.mk xs)

/-- Read inside an aligned window without slicing the source. -/
theorem Suffix.encodedByte (src : Suffix s i (xs++rest))
    (ok : i+j < s.utf8ByteSize) (hit : j < (utf8 xs).length) :
    s.getUtf8Byte (i+j) ok = (utf8 xs)[j] := by
  obtain ⟨before,rfl,rfl⟩ := src
  change ((before ++ (xs ++ rest)).flatMap _)[width before+j]'_ = _
  simp only [List.flatMap_append,←encoded_length before]
  rw [List.getElem_append_right (Nat.le_add_right ..)]
  simp only [Nat.add_sub_cancel_left]
  exact List.getElem_append_left hit

theorem Suffix.bound (h : Suffix s i (c :: cs)) (off : j < c.utf8Size) :
    i + j < s.utf8ByteSize := by
  rw [h.size, width_cons]
  omega

theorem Suffix.getByteAt (h : Suffix s i (c :: cs)) (off : j < c.utf8Size) :
    s.getUtf8Byte (i+j) (h.bound off) = (String.utf8EncodeChar c)[j]'(by simpa using off) := by
  have src : Suffix s i ([c]++cs) := h
  simpa [utf8] using src.encodedByte (h.bound off) (by simpa [utf8] using off)

theorem Suffix.getByte (h : Suffix s i (c :: cs)) (bound : i < s.utf8ByteSize) :
    s.getUtf8Byte i bound = lead c := by
  simpa [lead] using h.getByteAt c.utf8Size_pos

theorem Suffix.not_end (h : Suffix s 0 (c :: cs)) : (0 : String.Pos) ≠ s.endPos := by
  have inside : (0 : String.Pos) < s.endPos := h.inside
  intro e
  rw [← e] at inside
  contradiction

theorem filled (s : String) : s.isEmpty = false ↔ s.toList ≠ [] := by
  rcases s with ⟨_ | ⟨c,cs⟩⟩
  · decide
  · simp [String.isEmpty,(Suffix.start (String.mk (c :: cs))).not_end.symm]

theorem Suffix.drop_one (h : Suffix s 0 (c :: cs)) :
    s.toSubstring.drop 1 = ⟨s, s.next 0, s.endPos⟩ := by
  simp only [Substring.drop, String.toSubstring, Substring.nextn, Substring.next]
  change {str := s, startPos := 0 + (if (0 : String.Pos) = s.endPos then 0 else s.next 0), stopPos := s.endPos : Substring} = _
  rw [if_neg (h.not_end)]
  congr 1
  apply String.Pos.ext
  exact Nat.zero_add _

theorem Suffix.foldl {i : String.Pos} (h : Suffix s i.byteIdx cs) (f : α → Char → α) (init : α) :
    String.foldlAux f s s.endPos i init = cs.foldl f init := by
  induction cs generalizing i init with
  | nil =>
    have last : ¬ i < s.endPos := by
      change ¬ i.byteIdx < s.utf8ByteSize
      rw [h.empty]
      omega
    rw [String.foldlAux.eq_1, dif_neg last]
    rfl
  | cons c cs ih =>
    have inside : i < s.endPos := h.inside
    have first : s.get i = c := h.char
    rw [String.foldlAux.eq_1, dif_pos inside, first, ih h.next_tail]
    rfl

end ViveProofs.Text
