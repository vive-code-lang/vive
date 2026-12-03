-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Cursor

/-! Relate the actual UTF-8 replacement loop to substitution of a
    single scalar throughout a list of Unicode characters. -/
namespace ViveProofs.Text

def substitute (c : Char) (replacement : List Char) (xs : List Char) :=
  xs.flatMap fun x => if x = c then replacement else [x]

@[simp] theorem substitute_nil : substitute c ys [] = [] := rfl

@[simp] theorem substitute_cons (x : Char) :
    substitute c ys (x::xs) = (if x=c then ys else [x]) ++ substitute c ys xs := by
  simp [substitute]

theorem substitute_absent (absent : c ∉ xs) : substitute c ys xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mem_cons,not_or] at absent
    simp [Ne.symm absent.1,ih absent.2]

private theorem absent (small : width xs < c.utf8Size) : c ∉ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [width_cons] at small
    intro h
    rcases List.mem_cons.mp h with eq | h
    · subst c; omega
    · exact ih (by omega) h

private theorem size (c : Char) : (String.singleton c).endPos.byteIdx = c.utf8Size := by
  change width [c] = _
  simp

private theorem equal (c : Char) (h : Suffix s i (x::xs)) (fit : i + c.utf8Size ≤ s.endPos.byteIdx) :
    s.substrEq ⟨i⟩ (String.singleton c) 0 (String.singleton c).endPos.byteIdx ↔ x = c := by
  have pos := c.utf8Size_pos
  have head : (String.singleton c).get 0 = c := (Suffix.start _).char
  unfold String.substrEq
  rw [String.substrEq.loop.eq_1,dif_pos (by simp [size,pos]),h.char,head]
  by_cases same : x=c
  · subst x
    dsimp only
    rw [String.substrEq.loop.eq_1,dif_neg (by simp [size,shift_pos])]
    simp [size,fit]
  · simp [same]

private theorem add (i : Nat) (c : Char) : (⟨i⟩ : String.Pos) + String.singleton c = ⟨i+c.utf8Size⟩ := by
  apply String.Pos.ext
  change i + (String.singleton c).endPos.byteIdx = _
  simp [size]

private theorem chars (x y : String) : (x ++ y).data = x.data ++ y.data := rfl

private theorem remainder (h : Suffix s b xs) : s.extract ⟨b⟩ s.endPos = String.mk xs := by
  have stop : s.endPos = ⟨b + width xs⟩ := String.Pos.ext h.size
  rw [stop]
  apply Suffix.extract (ys := [])
  simpa

private theorem loop (xs before : List Char) (h : Suffix s b (before ++ xs)) (rep : String)
    (c : Char) (pos : 0 < (String.singleton c).endPos.byteIdx) (acc : String) :
    (String.replace.loop s (String.singleton c) rep pos acc ⟨b⟩ ⟨b+width before⟩).data =
      acc.data ++ before ++ substitute c rep.data xs := by
  have cur := h.advance
  rw [String.replace.loop.eq_1]
  by_cases fit : b+width before+c.utf8Size ≤ s.endPos.byteIdx
  · rw [dif_neg (by rw [size]; exact Nat.not_lt_of_ge fit)]
    cases xs with
    | nil =>
      have := cur.empty
      have := c.utf8Size_pos
      change b+width before+c.utf8Size ≤ s.utf8ByteSize at fit
      omega
    | cons x xs =>
      simp only [equal c cur fit]
      by_cases same : x = c
      · subst x
        rw [if_pos rfl,h.extract,add]
        have go := loop xs [] (show Suffix s _ ([] ++ xs) from cur.tail) rep c pos
          (acc ++ String.mk before ++ rep)
        simpa [chars] using go
      · rw [if_neg same,String.next,cur.char,shift_pos]
        have next : Suffix s b ((before ++ [x]) ++ xs) := by simpa using h
        have go := loop xs (before ++ [x]) next rep c pos acc
        simpa [same,Nat.add_assoc] using go
  · rw [dif_pos (by rw [size]; exact Nat.lt_of_not_ge fit),remainder h]
    have valid := cur.size
    change ¬ b+width before+c.utf8Size ≤ s.utf8ByteSize at fit
    have no : c ∉ xs := absent (by omega)
    simp [chars,substitute_absent no]
termination_by xs.length

theorem replace_scalar (s rep : String) (c : Char) :
    (s.replace (String.singleton c) rep).data = substitute c rep.data s.data := by
  have pos : 0 < (String.singleton c).endPos.byteIdx := by rw [size]; exact c.utf8Size_pos
  rw [String.replace,dif_neg (Nat.ne_of_gt pos)]
  simpa using loop s.data [] (Suffix.start s) rep c pos ""

end ViveProofs.Text
