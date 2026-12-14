-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Text

/-- Extraction stops after the requested scalars or at the end of the string. -/
theorem extractPrefix (xs ys : List Char) (pos pad : Nat) (past : pad = 0 ∨ ys = []) :
    String.extract.go₂ (xs ++ ys) ⟨pos⟩ ⟨pos + String.utf8ByteSize.go xs + pad⟩ = xs := by
  induction xs generalizing pos with
  | nil =>
    rcases past with rfl | rfl
    · cases ys <;> simp [String.extract.go₂,String.utf8ByteSize.go]
    · rfl
  | cons a xs ih =>
    have := a.utf8Size_pos
    have width : String.utf8ByteSize.go (a :: xs) = a.utf8Size + String.utf8ByteSize.go xs := Nat.add_comm _ _
    rw [width,←Nat.add_assoc pos,List.cons_append,String.extract.go₂,
      if_neg (by intro h; have := String.Pos.mk.inj h; omega)]
    exact congrArg (List.cons a) (ih (pos+a.utf8Size))

/-- A reader that kept the entire UTF-8 window can reuse the spelling. -/
theorem extractAll (s : String) : s.extract 0 s.endPos = s := by
  obtain ⟨_ | ⟨c,xs⟩⟩ := s
  · rfl
  have rest := extractPrefix (c::xs) [] 0 0 (.inl rfl)
  simpa [String.extract,String.extract.go₁,String.endPos,String.utf8ByteSize,String.utf8ByteSize.go,
    Nat.ne_of_gt c.utf8Size_pos] using congrArg String.mk rest

end Vive.Text
