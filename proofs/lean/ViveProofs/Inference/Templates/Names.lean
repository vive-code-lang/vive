-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Problem

/-! Every new specialization uses the current number of distinct
    requests as its decimal suffix. That suffix recovers the index
    even when the original name ends with digits. Consequently new
    names are fresh and a name identifies one nominal instance key. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

abbrev Key := String × Ty
abbrev Names := Std.HashMap Key String

def generated (base : String) (i : Nat) := base ++ "$instance" ++ toString i

private def digit (n : Nat) (c : Char) := if c.isDigit then 10*n + (c.toNat - '0'.toNat) else 0

private theorem dec_digit (d : Nat) (h : d < 10) :
    (Nat.digitChar d).isDigit = true ∧ (Nat.digitChar d).toNat - '0'.toNat = d := by
  have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem digit_step (n : Nat) : digit (n/10) (Nat.digitChar (n%10)) = n := by
  obtain ⟨yes, val⟩ := dec_digit (n%10) (by omega)
  simp only [digit, yes, ↓reduceIte, val]
  omega

private theorem digits (fuel n : Nat) (xs : List Char) (h : n < fuel) :
    (Nat.toDigitsCore 10 fuel n xs).foldl digit 0 = xs.foldl digit n := by
  induction fuel generalizing n xs with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.toDigitsCore]
    split
    · rename_i eq
      have last := digit_step n
      rw [eq] at last
      simp [last]
    · rw [ih _ _ (by omega), List.foldl_cons, digit_step]

def suffix (key : String) := key.toList.foldl digit 0

theorem suffix_generated (base : String) (i : Nat) : suffix (generated base i) = i := by
  change (base.toList ++ "$instance".toList ++ Nat.toDigitsCore 10 (i+1) i []).foldl digit 0 = i
  have reset (n : Nat) : "$instance".toList.foldl digit n = 0 := rfl
  rw [List.foldl_append, List.foldl_append, reset, digits _ _ _ (by omega)]
  rfl

theorem generated_index (h : generated a n = generated b m) : n = m := by
  simpa [suffix_generated] using congrArg suffix h

def Fresh (ns : Names) (name : String) := ∀ key : Key, ns[key]? ≠ some name

structure Numbered (ns : Names) : Prop where
  source : ∀ (k : Key) n, ns[k]? = some n → ∃ i, i < ns.size ∧ generated k.1 i = n
  covers : ∀ i, i < ns.size → ∃ (k : Key) (n : String), ns[k]? = some n ∧ suffix n = i
  unique : ∀ (k j : Key) n, ns[k]? = some n → ns[j]? = some n → k = j

theorem Numbered.empty : Numbered {} := ⟨by simp, by simp, by simp⟩

theorem Numbered.fresh (h : Numbered ns) (key : String) : Fresh ns (generated key ns.size) := by
  intro k hit
  obtain ⟨i, bound, eq⟩ := h.source k _ hit
  have := generated_index eq
  omega

theorem fresh_size {ns : Names} {k : Key} (miss : ns[k]? = none) (val : String) :
    (ns.insert k val).size = ns.size + 1 := by
  rw [Std.HashMap.size_insert, if_neg]
  simpa using miss

theorem kept {ns : Names} {k j : Key} (miss : ns[k]? = none) (hit : ns[j]? = some n) (val : String) :
    (ns.insert k val)[j]? = some n := by
  have ne : k ≠ j := by rintro rfl; rw [miss] at hit; cases hit
  simp [Std.HashMap.getElem?_insert, ne, hit]

theorem Numbered.bound {k : Key} (h : Numbered ns) (hit : ns[k]? = some n) : suffix n < ns.size := by
  obtain ⟨i, b, rfl⟩ := h.source _ _ hit
  simpa [suffix_generated] using b

/-- Inserting a new nominal key adds one fresh name. The following
    insertion will use the successor index. -/
theorem Numbered.insert {k : Key} (h : Numbered ns) (miss : ns[k]? = none) :
    Numbered (ns.insert k (generated k.1 ns.size)) := by
  have size := fresh_size miss (generated k.1 ns.size)
  have fresh := h.fresh k.1
  constructor
  · intro key n hit
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hit
    split at hit
    · rename_i eq
      subst key
      exact ⟨ns.size, by omega, Option.some.inj hit⟩
    · obtain ⟨i, bound, val⟩ := h.source _ _ hit
      exact ⟨i, by omega, val⟩
  · intro i range
    by_cases prev : i < ns.size
    · obtain ⟨key, val, known_, eq⟩ := h.covers i prev
      exact ⟨key, val, kept miss known_ _, eq⟩
    have last : i = ns.size := by omega
    exact ⟨k, generated k.1 ns.size, by simp, (suffix_generated ..).trans last.symm⟩
  intro a b name left right
  simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at left right
  split at left <;> split at right
  · subst a; subst b; rfl
  · exact (fresh b (right.trans left.symm)).elim
  · exact (fresh a (left.trans right.symm)).elim
  · exact h.unique _ _ _ left right

end ViveProofs.Inference.Templates
