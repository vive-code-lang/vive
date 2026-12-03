-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Codes
import ViveProofs.Grammar.Identifier
import Vive.Core.Result

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

/-- Code members use unquoted ASCII names and are unique within a family. -/
structure Legal (xs : List String) : Prop where
  unique : xs.Nodup
  valid : ∀ s ∈ xs, Grammar.Lexical.Name s

theorem Legal.prefix (h : Legal (xs ++ tail)) : Legal xs :=
  ⟨(List.pairwise_append.mp h.unique).1, fun x mem => h.valid x (List.mem_append.mpr (.inl mem))⟩

theorem Legal.extends (h : Legal xs) (name : String) :
    Legal (xs ++ [name]) ↔ Grammar.Lexical.Name name ∧ name ∉ xs := by
  constructor
  · intro valid
    refine ⟨valid.valid _ (by simp),?_⟩
    intro old
    exact (List.pairwise_append.mp valid.unique).2.2 _ old _ (by simp) rfl
  · rintro ⟨valid,fresh⟩
    refine ⟨List.pairwise_append.mpr ⟨h.unique,by simp,?_⟩,?_⟩
    · intro x hx y hy eq
      cases List.mem_singleton.mp hy
      exact fresh (eq ▸ hx)
    · intro x hx
      rcases List.mem_append.mp hx with left | right
      · exact h.valid _ left
      · cases List.mem_singleton.mp right; exact valid

/-- A key denotes precisely its zero-based position in the authored list. -/
structure Indexed (values : CodeGroup) (names : List String) : Prop where
  legal : Legal names
  size : values.size = names.length
  ordinal : ∀ (k : String) (n : Nat), values[k]? = some n ↔ names[n]? = some k

theorem Indexed.empty : Indexed {} [] :=
  ⟨⟨by simp,by simp⟩,by simp,by simp⟩

theorem Indexed.member (h : Indexed m xs) (k : String) : k ∈ m ↔ k ∈ xs := by
  rw [Std.HashMap.mem_iff_contains, Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists,
    List.mem_iff_getElem?]
  simp only [h.ordinal]

private theorem append_iff {xs : List String} {i : Nat} :
    (xs ++ [new])[i]? = some k ↔ xs[i]? = some k ∨ i = xs.length ∧ new = k := by
  rw [List.getElem?_append]
  by_cases earlier : i < xs.length
  · simp [earlier, Nat.ne_of_lt earlier]
  · simp only [if_neg earlier, List.getElem?_singleton, List.getElem?_eq_none (Nat.le_of_not_gt earlier)]
    by_cases at_ : i = xs.length
    · simp [at_]
    · simp [at_, show i - xs.length ≠ 0 by omega]

theorem Indexed.insert (h : Indexed m xs) (next : Legal (xs ++ [new])) :
    Indexed (m.insert new m.size) (xs ++ [new]) := by
  obtain ⟨_,fresh⟩ := (h.legal.extends _).mp next
  have missing : new ∉ m := fun mem => fresh ((h.member _).mp mem)
  refine ⟨next, by simp [Std.HashMap.size_insert, missing, h.size], ?_⟩
  intro k i
  rw [append_iff, ← h.ordinal, Std.HashMap.getElem?_insert]
  by_cases same : new = k
  · subst k
    simp [Std.HashMap.getElem?_eq_none missing, h.size, eq_comm]
  · simp [same]

/-- Appending names preserves every already assigned ordinal. -/
theorem Indexed.compatible {k : String} (old : Indexed a xs) (extended : Indexed b (xs ++ extra))
    (hit : a[k]? = some i) : b[k]? = some i := by
  have here := (old.ordinal k i).mp hit
  apply (extended.ordinal k i).mpr
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1]
  exact here

end ViveProofs.Codes
