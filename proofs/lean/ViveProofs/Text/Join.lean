-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Split

/-! Joining source fields and adding one final field. A location path
    may already contain the delimiter, including empty fields. -/
namespace ViveProofs.Text

private theorem chars (x y : String) : (x ++ y).data = x.data ++ y.data := rfl

private theorem joined (xs : List String) (pre current sep : String) :
    (String.intercalate.go (pre ++ current) sep xs).data =
      pre.data ++ (String.intercalate.go current sep xs).data := by
  induction xs generalizing current with
  | nil => rfl
  | cons x xs ih =>
    have both : pre ++ current ++ sep ++ x = pre ++ (current ++ sep ++ x) := by
      apply String.ext
      simp [chars]
    rw [String.intercalate.go,String.intercalate.go,both,ih]

theorem intercalate_cons (sep a : String) (xs : List String) (more : xs ≠ []) :
    String.intercalate sep (a::xs) = a ++ sep ++ String.intercalate sep xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    apply String.ext
    exact joined xs (a ++ sep) x sep

theorem Delimited.join (h : Delimited sep src fields) :
    String.intercalate (String.singleton sep) fields = String.mk src := by
  induction h with
  | last => rfl
  | more _ tail ih =>
    rw [intercalate_cons _ _ _ tail.nonempty,ih]
    apply String.ext
    simp [chars,String.singleton]

theorem Delimited.snoc (h : Delimited sep src fields) (plain : sep ∉ field.toList) :
    Delimited sep (src ++ sep :: field.toList) (fields ++ [field]) := by
  induction h with
  | last one => exact .more one (.last plain)
  | more head tail ih => simpa using Delimited.more head ih

theorem split_join (src : String) (sep : Char) :
    let s := String.singleton sep
    String.intercalate s (src.splitOn s) = src :=
  ((splitOn_iff src sep).mp rfl).join

theorem split_last (src : String) (sep : Char) (plain : sep ∉ field.toList) :
    let s := String.singleton sep
    (src ++ s ++ field).splitOn s = src.splitOn s ++ [field] := by
  apply (splitOn_iff _ sep).mpr
  have added := ((splitOn_iff src sep).mp rfl).snoc plain
  simpa [chars,String.singleton] using added

theorem Delimited.separate {sep : Char} {xs : List String} (some_ : xs ≠ [])
    (clean : ∀ s ∈ xs, sep ∉ s.toList) :
    Delimited sep (String.intercalate (String.singleton sep) xs).toList xs := by
  induction xs with
  | nil => exact (some_ rfl).elim
  | cons s xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp clean
    by_cases more : xs = []
    · subst xs
      exact .last first
    rw [intercalate_cons _ _ _ more]
    simpa [String.toList,String.singleton] using Delimited.more first (ih more rest)

theorem Delimited.excludes (parts : Delimited sep src fields) (other : c ≠ sep)
    (clean : ∀ s ∈ fields, c ∉ s.toList) : c ∉ src := by
  induction parts with
  | last => exact clean _ (by simp)
  | more _ _ ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp clean
    simpa [other] using And.intro first (ih rest)

end ViveProofs.Text
