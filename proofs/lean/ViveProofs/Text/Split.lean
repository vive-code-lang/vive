-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Cursor

/-! Character grammar for the fields in a delimited string. The Core reader
    uses a single scalar delimiter for header fields, origins, module paths,
    and lines. Consecutive separators produce empty fields. -/
namespace ViveProofs.Text

inductive Delimited (sep : Char) : List Char → List String → Prop where
  | last (plain : sep ∉ xs) : Delimited sep xs [String.mk xs]
  | more (plain : sep ∉ xs) (next : Delimited sep ys rest) :
      Delimited sep (xs ++ sep :: ys) (String.mk xs :: rest)

namespace Delimited

theorem total (src : List Char) (sep : Char) : ∃ fields, Delimited sep src fields := by
  induction src with
  | nil => exact ⟨_, .last (by simp)⟩
  | cons c cs ih =>
    obtain ⟨_, h⟩ := ih
    by_cases same : sep = c
    · subst c
      exact ⟨_, .more (xs := []) (by simp) h⟩
    · cases h with
      | last h => exact ⟨_, .last (by simp [same,h])⟩
      | @more xs _ _ h tail => exact ⟨_, .more (xs := c :: xs) (by simp [same,h]) tail⟩

theorem nonempty (h : Delimited sep src fields) : fields ≠ [] := by cases h <;> simp

theorem clean (h : Delimited sep src fields) : ∀ f ∈ fields, sep ∉ f.toList := by
  induction h with
  | last h => simpa
  | more h _ ih => exact List.forall_mem_cons.mpr ⟨h, ih⟩

theorem one : Delimited sep src [a] ↔ src = a.toList ∧ sep ∉ src := by
  constructor
  · intro h
    cases h with
    | last h => exact ⟨rfl, h⟩
    | more _ tail => exact (tail.nonempty rfl).elim
  · rintro ⟨rfl, h⟩
    exact .last h

theorem two : Delimited sep src [a,b] ↔ src = a.toList ++ sep :: b.toList ∧
    sep ∉ a.toList ∧ sep ∉ b.toList := by
  constructor
  · intro h
    cases h with
    | more h k =>
      obtain ⟨rfl,clean⟩ := one.mp k
      exact ⟨rfl,h,clean⟩
  · rintro ⟨rfl, h, k⟩
    exact .more h (.last k)

end Delimited

private def splitAux (s : String) (sep : Char) (b i : Nat) (acc : List String) :=
  s.splitOnAux (String.singleton sep) ⟨b⟩ ⟨i⟩ 0 acc

private theorem atEnd (h : Suffix s i []) :
    splitAux s sep b i acc = (s.extract ⟨b⟩ ⟨i⟩ :: acc).reverse := by
  have last : s.atEnd ⟨i⟩ := decide_eq_true (Nat.le_of_eq h.empty.symm)
  rw [splitAux, String.splitOnAux.eq_1, if_pos last]

private theorem step (h : Suffix s i (c :: cs)) :
    splitAux s sep b i acc =
      if c = sep then splitAux s sep (i + c.utf8Size) (i + c.utf8Size)
        (s.extract ⟨b⟩ ⟨i⟩ :: acc) else splitAux s sep b (i + c.utf8Size) acc := by
  have inside : ¬ s.atEnd ⟨i⟩ := fun e => Nat.not_le.mpr h.inside (of_decide_eq_true e)
  have get : (String.singleton sep).get 0 = sep := (Suffix.start (String.singleton sep)).char
  have next : (String.singleton sep).next 0 = ⟨sep.utf8Size⟩ := by
    rw [String.next, get]
    exact congrArg String.Pos.mk (Nat.zero_add _)
  have last : (String.singleton sep).atEnd ⟨sep.utf8Size⟩ := by
    change decide (width [sep] ≤ sep.utf8Size)
    simp
  rw [splitAux, String.splitOnAux.eq_1, if_neg inside, h.char]
  rw [get]
  by_cases same : c = sep
  · subst c
    have sub : (⟨i + sep.utf8Size⟩ : String.Pos) - ⟨sep.utf8Size⟩ = ⟨i⟩ :=
      congrArg String.Pos.mk (Nat.add_sub_cancel i sep.utf8Size)
    simp only [beq_self_eq_true, next, last, if_true]
    simp only [String.next, h.char, shift_pos, sub]
    rfl
  · have ne : ¬ (c == sep) := by simpa using same
    rw [if_neg ne, if_neg same]
    change splitAux s sep b (s.next ⟨i⟩).byteIdx acc = _
    rw [h.next]

private theorem skip (h : Suffix s i (xs ++ ys)) (plain : sep ∉ xs) :
    splitAux s sep b i acc = splitAux s sep b (i + width xs) acc := by
  induction xs generalizing i with
  | nil => simp
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at plain
    rw [step h, if_neg (Ne.symm plain.1), ih h.tail plain.2, width_cons, Nat.add_assoc]

private theorem Delimited.aux (fields : Delimited sep src parts) (h : Suffix s i src) :
    splitAux s sep i i acc = acc.reverse ++ parts := by
  induction fields generalizing i acc with
  | @last xs plain =>
    have win : Suffix s i (xs ++ []) := by simpa
    rw [skip win plain, atEnd win.advance, win.extract, List.reverse_cons]
  | more plain tail ih =>
    have pivot := h.advance
    rw [skip h plain, step pivot, if_pos rfl, h.extract, ih pivot.tail]
    simp

theorem splitOn_iff (s : String) (sep : Char) :
    s.splitOn (String.singleton sep) = fields ↔ Delimited sep s.toList fields := by
  have complete {parts} (h : Delimited sep s.toList parts) :
      s.splitOn (String.singleton sep) = parts := by
    have ne : ¬ (String.singleton sep == "") := by
      intro e
      have eq : [sep] = [] := congrArg String.toList (eq_of_beq e)
      cases eq
    rw [String.splitOn, if_neg ne]
    exact h.aux (Suffix.start s) (acc := [])
  constructor
  · intro e
    obtain ⟨_, h⟩ := Delimited.total s.toList sep
    rw [← e,complete h]
    exact h
  · exact complete

theorem splitOn_one (s : String) (sep : Char) :
    s.splitOn (String.singleton sep) = [a] ↔ s = a ∧ sep ∉ s.toList := by
  rw [splitOn_iff,Delimited.one]
  exact and_congr_left fun _ => ⟨congrArg String.mk, congrArg String.toList⟩

theorem splitOn_two (s : String) (sep : Char) :
    s.splitOn (String.singleton sep) = [a,b] ↔
      s.toList = a.toList ++ sep :: b.toList ∧ sep ∉ a.toList ∧ sep ∉ b.toList := by
  rw [splitOn_iff,Delimited.two]

theorem Delimited.initial (fields : Delimited sep chars parts) :
    parts.head! = String.mk (chars.takeWhile (· != sep)) := by
  have plain (xs : List Char) (no : sep ∉ xs) : ∀ c ∈ xs, c != sep := by
    intro c mem
    exact bne_iff_ne.mpr (fun eq => no (eq ▸ mem))
  cases fields with
  | last no =>
    have same := List.takeWhile_append_of_pos (l₂ := []) (plain _ no)
    simp only [List.append_nil,List.takeWhile_nil] at same
    rw [same]; rfl
  | more no rest => rw [List.takeWhile_append_of_pos (plain _ no)]; simp; rfl

theorem splitOn_head (s : String) (sep : Char) :
    (s.splitOn (String.singleton sep)).head! = String.mk (s.toList.takeWhile (· != sep)) :=
  ((splitOn_iff _ _).mp rfl).initial

end ViveProofs.Text
