-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Cursor

/-! Character replacement at an aligned UTF-8 cursor, including
    replacements that change the encoded width of the character. -/
namespace ViveProofs.Text

private theorem set_aux (before : List Char) (p : Nat) :
    String.utf8SetAux d (before ++ c :: rest) ⟨p⟩ ⟨p + width before⟩ = before ++ d :: rest := by
  induction before generalizing p with
  | nil => simp [String.utf8SetAux]
  | cons a tail ih =>
    have ne : p ≠ p + width (a :: tail) := by
      have h := width_pos (xs := a :: tail) (by simp)
      omega
    rw [List.cons_append, String.utf8SetAux, if_neg (fun h => ne (String.Pos.mk.inj h)),
      shift_pos, width_cons, ←Nat.add_assoc, ih, List.cons_append]

theorem set_at (before : List Char) (c d : Char) (rest : List Char) :
    (String.mk (before ++ c :: rest)).set ⟨width before⟩ d = String.mk (before ++ d :: rest) := by
  apply String.ext
  simpa [String.set] using set_aux (d := d) (c := c) (rest := rest) before 0

/-- The result of mapping from a scalar boundary retains its prefix. -/
theorem map_from (f : Char → Char) (before rest : List Char) :
    String.mapAux f ⟨width before⟩ (String.mk (before ++ rest)) =
      String.mk (before ++ rest.map f) := by
  induction rest generalizing before with
  | nil =>
    have last : (String.mk (before ++ [])).atEnd ⟨width before⟩ := by
      change decide (width (before ++ []) ≤ width before) = true
      simp
    rw [String.mapAux.eq_1, dif_pos last, List.map_nil]
  | cons c rest ih =>
    have site (a : Char) : Suffix (String.mk (before ++ a :: rest)) (width before) (a :: rest) :=
      ⟨before,rfl,rfl⟩
    have here : ¬ (String.mk (before ++ c :: rest)).atEnd ⟨width before⟩ := by
      change ¬ decide (_ ≤ width before) = true
      exact fun h => Nat.not_le_of_gt (site c).inside (of_decide_eq_true h)
    rw [String.mapAux.eq_1, dif_neg here, (site c).char]
    dsimp only
    rw [set_at]
    have pos : (String.mk (before ++ f c :: rest)).next ⟨width before⟩ = ⟨width (before ++ [f c])⟩ := by
      apply String.Pos.ext
      simp [(site (f c)).next]
    rw [pos]
    simpa using ih (before ++ [f c])

theorem map_chars (s : String) (f : Char → Char) : (s.map f).toList = s.toList.map f :=
  congrArg String.toList (map_from f [] s.toList)


theorem contains_false_iff (s : String) (c : Char) : s.contains c = false ↔ c ∉ s.toList := by
  have fn : (fun x : Char => !!(x == c)) = (· == c) := by funext x; simp
  have h := (Suffix.start s).all (fun x => !(x == c))
  rw [fn] at h
  change s.contains c = false ↔ _ at h
  rw [h]
  constructor
  · intro all found
    have := all c found
    simp at this
  · intro absent a hit
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    exact fun eq => absent (eq ▸ hit)

end ViveProofs.Text
