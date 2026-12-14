-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas

namespace Vive.Analysis

/-- Remove duplicate keys in order of first occurrence. -/
abbrev unique [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) := xs.eraseDups

variable {α : Type u} [BEq α] [Hashable α] [LawfulBEq α]

@[specialize] private def collect : List α → Std.HashSet α → List α → List α
  | [], _, out => out.reverse
  | x :: rest, seen, out =>
    if seen.contains x then collect rest seen out else collect rest (seen.insert x) (x :: out)

private theorem collect_eq (xs : List α) (seen : Std.HashSet α) (out : List α)
    (same : ∀ x, seen.contains x = out.elem x) :
    collect xs seen out = List.eraseDups.loop xs out := by
  induction xs generalizing seen out with
  | nil => rfl
  | cons x rest ih =>
    simp only [collect,List.eraseDups.loop,same]
    cases out.elem x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · apply ih
      intro y
      simp [Std.HashSet.contains_insert,same,Bool.beq_comm]
    · exact ih _ _ same

/-- A long list can contain just a few distinct keys. Prepare the index
    once there are enough distinct keys and enough entries left to use it. -/
@[specialize] private def start : List α → List α → Nat → List α
  | [], out, _ => out.reverse
  | x :: rest, out, n =>
    if out.elem x then start rest out n
    else
      let fresh := x :: out
      match n with
      | 0 =>
        let width := fresh.length
        if (rest.drop width).isEmpty then List.eraseDups.loop rest fresh
        else
          let seen := Std.HashSet.emptyWithCapacity (2 * width)
          collect rest (seen.insertMany fresh) fresh
      | k+1 => start rest fresh k

private theorem start_eq (xs out : List α) (n : Nat) :
    start xs out n = List.eraseDups.loop xs out := by
  induction xs generalizing out n with
  | nil => rfl
  | cons x rest ih =>
    by_cases seen : x ∈ out
    · simp [start, List.eraseDups.loop, seen, ih]
    · cases n <;> simp [start, List.eraseDups.loop, seen, ih]
      intro _
      apply collect_eq
      intro y
      simp

private def indexed {α : Type u} [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) := start xs [] 16

@[csimp] private theorem unique_eq : @unique = @indexed := by
  funext α beq hashable lawful xs
  exact (start_eq xs [] _).symm

end Vive.Analysis
