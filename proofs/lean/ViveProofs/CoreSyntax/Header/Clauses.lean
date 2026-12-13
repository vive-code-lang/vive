-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import Vive.Source.Signature
import ViveProofs.CoreSyntax.Delimiter

/-!
# C-LEX-001 · Delimiters in physical signatures

An exit marker separates clauses at its first standalone token. A single
dash is the empty list. A leading equals sign on an exit adds the live
inputs to the explicit output list. Resolution of its names follows parsing.
-/

namespace ViveProofs.CoreSyntax.Header
open Vive.Source

theorem bind_iff {a : Except String α} {f : α → Except String β} :
    (a >>= f) = .ok out ↔ ∃ x, a = .ok x ∧ f x = .ok out :=
  except_bind_ok_iff

/-- A standalone marker belongs to neither of the two clauses. -/
def Split (marker : String) (words before after : List String) : Prop :=
  words = before ++ marker :: after ∧ marker ∉ before

theorem splitClause_iff : splitClause marker words = .ok (before,after) ↔ Split marker words before after := by
  unfold splitClause
  constructor
  · intro h
    cases eq : words.span (· != marker) with
    | mk pre post =>
      rw [eq] at h
      cases post with
      | nil => contradiction
      | cons w tail =>
        cases h
        have cut := cut_iff.mp eq
        have same : w = marker := by simpa using cut.stop w _ rfl
        rw [← same] at cut ⊢
        exact ⟨cut.source,fun hit => by simpa using cut.items w hit⟩
  · rintro ⟨src,first⟩
    have cut : Cut (· != marker) words before (marker :: after) := by
      refine ⟨src,?_,by simp⟩
      intro w mem
      have no : w ≠ marker := fun e => first (e ▸ mem)
      simpa
    rw [cut.read]
    rfl

def Contents (raw words : List String) : Prop :=
  (raw = ["-"] ∧ words = []) ∨ (raw ≠ [] ∧ raw ≠ ["-"] ∧ words = raw)

theorem items_iff : Signature.items raw = .ok words ↔ Contents raw words := by
  unfold Signature.items Contents
  split <;> simp_all [pure, Except.pure, throw, eq_comm]

def Mask (names : List String) (out : Exit) :=
  (out.inheritEntry = true ∧ names = "=" :: out.fields) ∨
    (out.inheritEntry = false ∧ names.head? ≠ some "=" ∧ names = out.fields)

theorem mask_iff : Signature.mask names = out ↔ Mask names out := by
  rcases out with ⟨inherit,fields⟩
  cases names with
  | nil => simp [Signature.mask,Mask,eq_comm]
  | cons head tail =>
    by_cases eq : head = "=" <;> simp [Signature.mask,Mask,eq,eq_comm]

def ExitClause (raw : List String) (out : Exit) : Prop :=
  (out.inheritEntry = true ∧ raw = "=" :: out.fields) ∨
    (out.inheritEntry = false ∧ raw.head? ≠ some "=" ∧ Contents raw out.fields)

theorem exit_iff : Signature.exit raw = .ok out ↔ ExitClause raw out := by
  rcases out with ⟨inherit,fields⟩
  cases raw with
  | nil => simp [Signature.exit,Signature.items,ExitClause,Contents,throw,bind,Except.bind]
  | cons head tail =>
    by_cases eq : head = "=" <;> by_cases empty : head :: tail = ["-"] <;>
      simp [Signature.exit,Signature.items,ExitClause,Contents,Signature.mask,eq,empty,eq_comm,pure,Except.pure,bind,Except.bind]

end ViveProofs.CoreSyntax.Header
