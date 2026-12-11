-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import ViveProofs.Text.Suffix
import ViveProofs.Text.Join

/-! A reverse UTF-8 scan finds the final separator and preserves
    every character on both sides, including empty components. -/
namespace ViveProofs.Text
open Vive.Identifier (qualified short)

private theorem back (h : Suffix s i (c :: cs)) :
    s.revPosOfAux sep ⟨i + c.utf8Size⟩ =
      if c = sep then some ⟨i⟩ else s.revPosOfAux sep ⟨i⟩ := by
  have nz : (⟨i + c.utf8Size⟩ : String.Pos) ≠ 0 := by
    intro e
    have := String.Pos.mk.inj e
    have := c.utf8Size_pos
    omega
  rw [String.revPosOfAux.eq_1, dif_neg nz]
  simp only [h.prev,h.char,beq_iff_eq]

private theorem skip_end (h : Suffix s i cs) (plain : sep ∉ cs) :
    s.revPosOf sep = s.revPosOfAux sep ⟨i⟩ := by
  induction cs generalizing i with
  | nil => rw [h.empty]; rfl
  | cons c cs ih =>
    simp only [List.mem_cons,not_or] at plain
    rw [ih h.tail plain.2,back h,if_neg (Ne.symm plain.1)]

theorem unqualified (plain : '.' ∉ s.toList) : qualified s = none := by
  have no := skip_end (Suffix.start s) plain
  change s.revPosOf '.' = s.revPosOfAux '.' 0 at no
  rw [String.revPosOfAux.eq_1,dif_pos rfl] at no
  simp [qualified,Vive.splitAtLast?,no]

theorem splitAtLast_join (plain : sep ∉ label.toList) :
    Vive.splitAtLast? (q ++ String.singleton sep ++ label) sep = some (q,label) := by
  let s := q ++ String.singleton sep ++ label
  have all_ : Suffix s 0 (q.toList ++ sep :: label.toList) := by
    simpa [s] using Suffix.start s
  have separator := all_.advance
  have last := separator.tail
  have found := skip_end last plain
  rw [back separator,if_pos rfl] at found
  change Vive.splitAtLast? s sep = _
  unfold Vive.splitAtLast?
  rw [found]
  have chars : Suffix s (0 + width q.toList + sep.utf8Size) (label.toList ++ []) := by simpa using last
  simp only [bind,Option.bind,pure,shift_pos]
  change some (s.extract ⟨0⟩ _,s.extract _ ⟨s.utf8ByteSize⟩) = _
  rw [all_.extract,last.size,chars.extract]
  rfl

theorem qualified_join (plain : '.' ∉ label.toList) :
    qualified (q ++ "." ++ label) = some (q,label) := splitAtLast_join plain

private theorem suffix_or_plain (s : String) :
    ('.' ∉ s.toList) ∨ ∃ q n, s = q ++ "." ++ n ∧ '.' ∉ n.toList := by
  obtain ⟨xs⟩ := s
  induction xs with
  | nil => exact .inl (by simp)
  | cons c cs ih =>
    rcases ih with plain | ⟨q,n,eq,plain⟩
    · by_cases dot : c = '.'
      · subst c; exact .inr ⟨"",String.mk cs,rfl,plain⟩
      · exact .inl (by simpa [Ne.symm dot])
    · refine .inr ⟨String.mk (c :: q.toList),n,?_,plain⟩
      exact congrArg (fun s : String => String.mk (c :: s.toList)) eq

theorem unqualified_iff : qualified s = none ↔ '.' ∉ s.toList := by
  refine ⟨?_,unqualified⟩
  intro hit
  rcases suffix_or_plain s with plain | ⟨_,_,rfl,plain⟩
  · exact plain
  · rw [qualified_join plain] at hit; cases hit

theorem qualified_iff : qualified s = some (q,n) ↔ s = q ++ "." ++ n ∧ '.' ∉ n.toList := by
  constructor
  · intro found
    rcases suffix_or_plain s with plain | ⟨_,_,rfl,plain⟩
    · rw [unqualified plain] at found; cases found
    · rw [qualified_join plain] at found
      cases Option.some.inj found
      exact ⟨rfl,plain⟩
  · rintro ⟨rfl,plain⟩
    exact qualified_join plain

theorem short_eq (s : String) : short s = (s.splitOn ".").getLast! := by
  unfold short
  rcases suffix_or_plain s with plain | ⟨q,n,rfl,plain⟩
  · have parts : s.splitOn "." = [s] := (splitOn_one s '.').mpr ⟨rfl,plain⟩
    rw [parts,unqualified plain]; rfl
  · have parts : (q ++ "." ++ n).splitOn "." = q.splitOn "." ++ [n] := split_last q '.' plain
    rw [parts,qualified_join plain]
    cases q.splitOn "." with
    | nil => rfl
    | cons x xs =>
      change n = ((x :: xs) ++ [n]).getLast _
      rw [List.getLast_append]
      simp

end ViveProofs.Text
