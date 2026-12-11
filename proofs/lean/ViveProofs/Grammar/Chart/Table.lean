-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas
import ViveProofs.Grammar.Chart.Query

namespace ViveProofs.Grammar.Chart
open Std

variable {α : Type}

private def has (endAt : α → Nat) (xs : List α) (n : Nat) := xs.any (fun x => endAt x == n)

def merge (endAt : α → Nat) (xs : List α) : List α → List α
  | [] => xs
  | y :: ys => merge endAt (if has endAt xs (endAt y) then xs else y :: xs) ys

private theorem has_merge (f : α → Nat) (xs ys : List α) (n : Nat) :
    has f (merge f xs ys) n = (has f xs n || has f ys n) := by
  induction ys generalizing xs with
  | nil => simp [merge, has]
  | cons y ys ih =>
    rw [merge, ih]
    by_cases atN : f y = n
    · subst n
      split <;> simp_all [has]
    · have no : (f y == n) = false := by simpa using atN
      split <;> simp [has, no]

private theorem width_merge (f : α → Nat) (xs ys : List α) : xs.length ≤ (merge f xs ys).length := by
  induction ys generalizing xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [merge]
    split
    · exact ih xs
    · exact Nat.le_trans (Nat.le_succ _) (ih (y :: xs))

theorem no_new_iff (f : α → Nat) (xs ys : List α) :
    (merge f xs ys).length = xs.length ↔ Covers f ys xs := by
  induction ys generalizing xs with
  | nil => simp [merge, Covers]
  | cons y ys ih =>
    have change : (merge f (y::xs) ys).length ≠ xs.length :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (width_merge f (y :: xs) ys))
    rw [merge]
    split <;> rename_i h
    · rw [ih]
      simp [has, List.any_eq_true] at h
      simp [Covers, h]
    · simp [has, List.any_eq_true] at h
      simp [Covers, change]
      exact fun x a b => (h x a b).elim

variable {κ : Type} {δ : κ → Type} [BEq κ] [Hashable κ] [LawfulBEq κ]

abbrev Table (δ : κ → Type) [BEq κ] [Hashable κ] := DHashMap κ (fun k => List (δ k))

def row (t : Table δ) (k : κ) := t.getD k []

def SeenLe (s t : HashSet κ) := ∀ k, s.contains k → t.contains k

omit [LawfulBEq κ] in
theorem SeenLe.refl (s : HashSet κ) : SeenLe s s := fun _ h => h

omit [LawfulBEq κ] in
theorem SeenLe.trans {s t u : HashSet κ} (a : SeenLe s t) (b : SeenLe t u) : SeenLe s u :=
  fun k h => b k (a k h)

theorem SeenLe.insert (s : HashSet κ) (k : κ) : SeenLe s (s.insert k) :=
  fun _ h => by simp [HashSet.contains_insert, h]

private def missing (xs : List α) (known : α → Bool) := (xs.filter (!known ·)).length

private theorem missing_le (xs : List α) {s t : α → Bool} (h : ∀ x, s x → t x) :
    missing xs t ≤ missing xs s := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x
    cases a : s x <;> cases b : t x <;> simp [missing, a, b] at * <;> omega

private theorem missing_lt (xs : List α) {s t : α → Bool} (h : ∀ x, s x → t x)
    (newAt : x ∈ xs) (old : ¬s x) (new : t x) : missing xs t < missing xs s := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp newAt with rfl | later
    · simpa [missing, old, new] using Nat.lt_succ_of_le (missing_le ys h)
    · specialize ih later
      have hy := h y
      cases a : s y <;> cases b : t y <;> simp [missing, a, b] at * <;> omega

/-- Opening a previously unseen site decreases this measure. -/
noncomputable def unvisited (p : Problem δ) (s : HashSet κ) := missing p.finiteKeys.choose s.contains

theorem opens (p : Problem δ) {s t : HashSet κ} (fresh : ¬s.contains k) (ext : SeenLe (s.insert k) t) :
    unvisited p t < unvisited p s :=
  missing_lt _ ((SeenLe.insert s k).trans ext) (p.finiteKeys.choose_spec k) fresh (ext k (by simp))

private noncomputable def facts (p : Problem δ) : List (κ × Nat) :=
  p.finiteKeys.choose.flatMap fun k => p.finiteStops.choose.map (k, ·)

private def present (p : Problem δ) (t : Table δ) (site : κ × Nat) :=
  has (p.endpoint site.1) (row t site.1) site.2

/-- Discovery of a fresh endpoint decreases this measure over the chart.
    The finite product is erased from the executable. -/
noncomputable def remaining (p : Problem δ) (t : Table δ) := missing (facts p) (present p t)

theorem inserts (p : Problem δ) (t : Table δ) (k : κ) (ys : List (δ k))
    (added : (merge (p.endpoint k) (row t k) ys).length ≠ (row t k).length) :
    remaining p (t.insert k (merge (p.endpoint k) (row t k) ys)) < remaining p t := by
  have notAll := mt (no_new_iff (p.endpoint k) (row t k) ys).mpr added
  unfold Covers at notAll
  simp at notAll
  obtain ⟨y, inY, new⟩ := notAll
  apply missing_lt (x := (k,p.endpoint k y))
  · rintro ⟨i, n⟩ h
    by_cases same : k = i
    · subst i
      simp [present, row, has_merge] at *
      exact Or.inl h
    · simpa [present, row, DHashMap.getD_insert, same] using h
  · exact List.mem_flatMap.mpr ⟨k, p.finiteKeys.choose_spec k,
      List.mem_map.mpr ⟨_,p.finiteStops.choose_spec k y,rfl⟩⟩
  · simpa [present, has, List.any_eq_true] using new
  · simp only [present, row, DHashMap.getD_insert_self, has_merge, Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨y, inY, by simp⟩)

end ViveProofs.Grammar.Chart
