-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan
import ViveProofs.Text.Trim

namespace ViveProofs.Text

theorem Suffix.scalarAt (h : Suffix s i (c :: cs)) : Vive.Text.scalarAt s i = c := by
  unfold Vive.Text.scalarAt
  split <;> exact h.char

private theorem Suffix.scan_cons (h : Suffix s i (c :: cs)) :
    Vive.Text.scan s p i = if p c then Vive.Text.scan s p (i + c.utf8Size) else i := by
  have live : ¬ s.atEnd ⟨i⟩ := fun past => Nat.not_le.mpr h.inside (of_decide_eq_true past)
  rw [Vive.Text.scan,dif_neg live]
  change (if p (s.get ⟨i⟩) then Vive.Text.scan s p (i + (s.get ⟨i⟩).utf8Size) else i) = _
  rw [h.char]

theorem Suffix.scan_all (h : Suffix s i cs) :
    Vive.Text.scan s p i = s.utf8ByteSize ↔ ∀ c ∈ cs, p c = true := by
  induction cs generalizing i with
  | nil => rw [Vive.Text.scan,dif_pos (by simp [String.atEnd,h.empty]),h.empty]; simp
  | cons c cs ih =>
    rw [h.scan_cons]
    by_cases ok : p c
    · simp [ok,ih h.tail]
    · simp [ok,Nat.ne_of_lt h.inside]

theorem Suffix.scan (h : Suffix s i cs) :
    Vive.Text.scan s p i = i + width (cs.takeWhile p) := by
  induction cs generalizing i with
  | nil => rw [Vive.Text.scan,dif_pos (by simp [String.atEnd,h.empty])]; simp
  | cons c cs ih =>
    rw [h.scan_cons]
    by_cases ok : p c
    · simp [ok,ih h.tail,Nat.add_assoc]
    · simp [ok]

theorem scan_contains (s : String) (c : Char) :
    (Vive.Text.scan s (· != c) != s.utf8ByteSize) = s.contains c := by
  rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,(Suffix.start s).scan_all,contains_iff]
  simp

theorem scan_either (s : String) (a b : Char) :
    (Vive.Text.scan s (fun c => c != a && c != b) != s.utf8ByteSize) =
      (s.contains a || s.contains b) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,(Suffix.start s).scan_all,Bool.or_eq_true,
    contains_iff,contains_iff]
  simp only [Bool.and_eq_true,bne_iff_ne,forall_and]
  by_cases hit : a ∈ s.toList
  · exact iff_of_true (fun h => h.1 a hit rfl) (.inl hit)
  by_cases other : b ∈ s.toList
  · exact iff_of_true (fun h => h.2 b other rfl) (.inr other)
  exact iff_of_false (fun h => h ⟨fun _ mem eq => hit (eq ▸ mem),
    fun _ mem eq => other (eq ▸ mem)⟩) (fun either => either.elim hit other)

theorem before_eq (s : String) (delimiter : Char) : Vive.Text.before s delimiter = s.takeWhile (· != delimiter) := by
  rw [Vive.Text.before,(Suffix.start s).scan,takeWhile]
  let p := fun c => c != delimiter
  have cut : Suffix s 0 (s.toList.takeWhile p ++ s.toList.dropWhile p) := by
    rw [List.takeWhile_append_dropWhile]
    exact Suffix.start s
  exact cut.extract

end ViveProofs.Text
