-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan
import ViveProofs.Text.Trim
import ViveProofs.Text.Split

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

theorem before_eq (s : String) (delimiter : Char) : Vive.Text.before s delimiter = s.takeWhile (· != delimiter) := rfl

private theorem split_first (hit : sep ∈ src) :
    ∃ xs ys : List Char, src = xs ++ sep :: ys ∧ sep ∉ xs := by
  obtain ⟨_,cuts⟩ := Delimited.total src sep
  cases cuts with
  | last no => contradiction
  | more no _ => exact ⟨_,_,rfl,no⟩

private theorem cut_pair (s : String) (shape : s.toList = xs ++ sep :: ys) (plain : sep ∉ xs) :
    let i := Vive.Text.scan s (· != sep)
    s.extract 0 ⟨i⟩ = String.mk xs ∧ s.extract ⟨i+sep.utf8Size⟩ s.endPos = String.mk ys := by
  have pos : Suffix s 0 (xs ++ sep :: ys) := shape ▸ Suffix.start s
  have pref : ∀ c ∈ xs, (c != sep) = true := by
    simp only [bne_iff_ne]
    intro c mem eq
    exact plain (eq ▸ mem)
  dsimp only
  rw [pos.scan, List.takeWhile_append_of_pos pref]
  simp only [List.takeWhile_cons,bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  constructor
  · exact pos.extract
  · have h := pos.advance.tail
    have full : Suffix s (0 + width xs + sep.utf8Size) (ys ++ []) := by simpa only [List.append_nil] using h
    simpa only [String.endPos,h.size] using full.extract

/-- Two fields are exactly the strings on either side of the first
    separator, provided the suffix contains no other separator. -/
theorem scan_pair (s : String) (sep : Char) (hit : s.contains sep) :
    let i := Vive.Text.scan s (· != sep)
    s.splitOn (String.singleton sep) = [a,b] ↔
      s.extract 0 ⟨i⟩ = a ∧ s.extract ⟨i+sep.utf8Size⟩ s.endPos = b ∧ ¬ b.contains sep := by
  dsimp only
  rw [splitOn_two,contains_iff]
  constructor
  · rintro ⟨shape,left,right⟩
    obtain ⟨p,q⟩ := cut_pair s shape left
    exact ⟨p,q,right⟩
  · rw [contains_iff] at hit
    obtain ⟨xs,ys,shape,left⟩ := split_first hit
    obtain ⟨p,q⟩ := cut_pair s shape left
    rw [p,q]
    rintro ⟨rfl,rfl,right⟩
    exact ⟨shape,left,right⟩

theorem hasPair_iff (s : String) (mark : Char) :
    Vive.Text.hasPair s mark ↔ [mark,mark] <:+: s.data := by
  let next := fun (n : UInt8) c => if n == 2 then n else if c == mark then n + 1 else 0
  have aux (xs : List Char) :
      (xs.foldl next 0 = 2 ↔ [mark,mark] <:+: xs) ∧
      (xs.foldl next 1 = 2 ↔ [mark] <+: xs ∨ [mark,mark] <:+: xs) ∧
      xs.foldl next 2 = 2 := by
    induction xs with
    | nil => simp
    | cons c cs ih =>
      rw [List.infix_cons_iff]
      by_cases h : mark = c <;> simp [List.foldl_cons,next,h,eq_comm (a := c)] at ih ⊢
      · exact ih.2
      · exact ⟨ih.1,ih.2.2⟩
  rw [Vive.Text.hasPair,beq_iff_eq,String.foldl,Suffix.foldl (i := 0) (Suffix.start s)]
  exact (aux s.toList).1

end ViveProofs.Text
