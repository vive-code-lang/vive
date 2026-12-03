-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature

/-!
# C-LEX-001 · Delimiters in physical signatures

An exit marker separates clauses at its first standalone token. A single
dash is the empty list. A leading equals sign on an exit adds the live
inputs to the explicit output list. Resolution of its names follows parsing.
-/

namespace ViveProofs.CoreSyntax.Header
open Vive.Source

theorem bind_iff {a : Except String α} {f : α → Except String β} :
    (a >>= f) = .ok out ↔ ∃ x, a = .ok x ∧ f x = .ok out := by
  cases a <;> simp [bind, Except.bind]

private theorem span_loop (p : α → Bool) (xs acc : List α) :
    List.span.loop p xs acc = (acc.reverse ++ xs.takeWhile p, xs.dropWhile p) := by
  induction xs generalizing acc with
  | nil => simp [List.span.loop]
  | cons x xs ih =>
    rw [List.span.loop.eq_2]
    cases h : p x <;> simp [h, ih]

private theorem span_eq (p : α → Bool) (xs : List α) : xs.span p = (xs.takeWhile p, xs.dropWhile p) :=
  span_loop p xs []

/-- A standalone marker belongs to neither of the two clauses. -/
def Split (marker : String) (words before after : List String) : Prop :=
  words = before ++ marker :: after ∧ marker ∉ before

private theorem first_marker (marker : String) (words : List String)
    (found : words.dropWhile (· != marker) = x :: rest) : x = marker := by
  induction words with
  | nil => contradiction
  | cons y ys ih =>
    by_cases same : y = marker
    · simp [same] at found
      exact found.1.symm
    · exact ih (by simpa [same] using found)

private theorem split_at (marker : String) (xs rest : List String) (first : marker ∉ xs) :
    (xs ++ marker :: rest).span (· != marker) = (xs, marker :: rest) := by
  rw [span_eq]
  induction xs with
  | nil => simp
  | cons head tail ih =>
    simp only [List.mem_cons, not_or] at first
    have ne := Ne.symm first.1
    obtain ⟨take, drop⟩ := Prod.mk.inj (ih first.2)
    simp [ne, take, drop]

private theorem first_not_mem (marker : String) (words : List String) :
    marker ∉ words.takeWhile (· != marker) := by
  induction words with
  | nil => simp
  | cons w ws ih =>
    by_cases h : w = marker
    · simp [h]
    · simp [h, Ne.symm h, ih]

theorem splitClause_iff : splitClause marker words = .ok (before,after) ↔ Split marker words before after := by
  unfold splitClause
  constructor
  · rw [span_eq]
    let p := fun w : String => w != marker
    cases h : words.dropWhile p with
    | nil => simp [h, p, throw]
    | cons head tail =>
      have mark := first_marker marker words h
      cases mark
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      constructor
      · simpa only [h] using (List.takeWhile_append_dropWhile (p := p) (l := words)).symm
      · exact first_not_mem _ _
  · rintro ⟨rfl, first⟩
    rw [split_at marker _ _ first]
    rfl

def Contents (raw words : List String) : Prop :=
  (raw = ["-"] ∧ words = []) ∨ (raw ≠ [] ∧ raw ≠ ["-"] ∧ words = raw)

theorem items_iff : Signature.items raw = .ok words ↔ Contents raw words := by
  unfold Signature.items Contents
  split <;> simp_all [pure, Except.pure, throw, eq_comm]

def ExitClause (raw : List String) (out : Exit) : Prop :=
  (out.inheritEntry = true ∧ raw = "=" :: out.fields) ∨
    (out.inheritEntry = false ∧ raw.head? ≠ some "=" ∧ Contents raw out.fields)

theorem exit_iff : Signature.exit raw = .ok out ↔ ExitClause raw out := by
  rcases out with ⟨inherit, fields⟩
  cases raw with
  | nil => simp [Signature.exit, Signature.items, ExitClause, Contents, throw, bind, Except.bind]
  | cons head tail =>
    by_cases eq : head = "="
    · subst head
      simp [Signature.exit, ExitClause, pure, Except.pure, eq_comm]
    · simp [Signature.exit, eq, bind_iff, items_iff, ExitClause, pure, Except.pure]
      simp [eq_comm, and_comm]

end ViveProofs.CoreSyntax.Header
