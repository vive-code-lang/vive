-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Unicode.Sentence

/-! Physical line boundaries in the source characters. A final line can
    end at EOF. CR is whitespace in the line that precedes LF. -/

namespace ViveProofs.CoreSyntax.Unicode
open ViveProofs.Text

/-- LF is the first scalar in the remainder when one exists. -/
structure FirstLine (src content rest : List Char) : Prop where
  split : src = content ++ rest
  noLF : '\n' ∉ content
  end_ : rest = [] ∨ rest.head? = some '\n'

theorem FirstLine.exists (src : List Char) : ∃ content rest, FirstLine src content rest := by
  induction src with
  | nil => exact ⟨[], [], rfl, by simp, .inl rfl⟩
  | cons c cs ih =>
    by_cases newline : c = '\n'
    · exact ⟨[], _, rfl, by simp, .inr (by simp [newline])⟩
    · obtain ⟨part,rest,h⟩ := ih
      exact ⟨c :: part,rest,by simp [h.split],by simp [Ne.symm newline,h.noLF],h.end_⟩

private theorem scalar_noLF (h : Suffix s i (c :: cs)) (ordinary : c ≠ '\n') (at_ : i ≤ j)
    (end_ : j < i+c.utf8Size) : byte s j ≠ 10 := by
  by_cases first : j = i
  · subst j
    exact mt (byte_is h '\n' (by decide)).mp ordinary
  · have high := interior h (j := j-i) (by omega) (by omega)
    rw [Nat.add_sub_of_le at_] at high
    intro lf
    rw [lf] at high
    have small : (10 : UInt8).toNat = 10 := rfl
    omega

private theorem noLF (h : Suffix s i (src ++ rest)) (no : '\n' ∉ src) :
    ∀ j, i ≤ j → j < i + width src → byte s j ≠ 10 := by
  induction src generalizing i with
  | nil => simp; omega
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at no
    rw [width_cons]
    intro j lo hi
    by_cases first : j < i+c.utf8Size
    · exact scalar_noLF h (Ne.symm no.1) lo first
    · exact ih h.tail no.2 j (by omega) (by omega)

theorem FirstLine.boundary (head : FirstLine src part rest) (h : Suffix s i src) :
    LineBoundary s i (i + width part) := by
  rw [head.split] at h
  refine ⟨by omega, by rw [h.size, width_append]; omega, Unicode.noLF h head.noLF, ?_⟩
  have after := h.advance
  rcases head.end_ with rfl | lf
  · intro inside
    rw [after.empty] at inside
    omega
  · cases rest with
    | nil => contradiction
    | cons c cs => intro _; exact (byte_is after '\n' (by decide)).mpr (Option.some.inj lf)

theorem FirstLine.next (line : FirstLine src part ('\n' :: rest)) (h : Suffix s i src) :
    Suffix s (Vive.Source.lineEnd s i + 1) rest := by
  rw [(lineEnd_iff (by rw [h.size]; omega)).mpr (line.boundary h)]
  rw [line.split] at h
  exact h.advance.tail

theorem physicalLine_iff (h : Suffix s i src) :
    (Vive.Source.lineEnd s i = stop ∧ Vive.Source.lineTokens ⟨s,⟨i⟩,⟨stop⟩⟩ = words) ↔
      ∃ part rest, FirstLine src part rest ∧ stop = i + width part ∧ Sentence part words := by
  have within : i ≤ s.utf8ByteSize := by rw [h.size]; omega
  constructor
  · rintro ⟨limit,lex⟩
    obtain ⟨part,rest,first⟩ := FirstLine.exists src
    have eq := ((lineEnd_iff within).mp limit).unique (first.boundary h)
    rw [eq] at lex
    rw [first.split] at h
    exact ⟨part, rest, first, eq, (lineTokens_iff h).mp lex⟩
  · rintro ⟨part,rest,first,rfl,lex⟩
    refine ⟨(lineEnd_iff within).mpr (first.boundary h),?_⟩
    rw [first.split] at h
    exact (lineTokens_iff h).mpr lex

/-- The physical line starting at a given character boundary. -/
theorem lineWords_iff (h : Suffix s i src) :
    Vive.Source.lineTokens ⟨s,⟨i⟩,⟨Vive.Source.lineEnd s i⟩⟩ = words ↔
      ∃ part rest, FirstLine src part rest ∧ Sentence part words := by
  constructor
  · intro e
    obtain ⟨part,rest,first,_,lex⟩ := (physicalLine_iff h).mp ⟨rfl,e⟩
    exact ⟨part,rest,first,lex⟩
  · rintro ⟨part,rest,first,lex⟩
    obtain ⟨eq,e⟩ := (physicalLine_iff h).mpr ⟨part,rest,first,rfl,lex⟩
    rwa [eq]

end ViveProofs.CoreSyntax.Unicode
