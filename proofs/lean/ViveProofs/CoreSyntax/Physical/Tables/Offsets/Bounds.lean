-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Build

/-! There is one more endpoint than payload rows. The final
    endpoint is also the maximum endpoint. -/
namespace ViveProofs.CoreSyntax.Physical.Tables.Offsets
open Vive.Compiler.Correspondence.Iteration (endpoints)

theorem length (xs : List (List α)) (start) : (endpoints start xs).length = xs.length + 1 := by
  induction xs generalizing start with
  | nil => rfl
  | cons _ _ ih => simp [endpoints,ih]

theorem bounds (xs : List (List α)) (m : n ∈ endpoints start xs) : start ≤ n ∧ n ≤ start + xs.flatten.length := by
  induction xs generalizing start with
  | nil => cases List.mem_singleton.mp m; simp
  | cons first more ih =>
    simp only [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp m with rfl | next
    · omega
    · obtain ⟨left,right⟩ := ih (start := start+first.length) next
      omega

theorem largest (xs : List (List α)) (start) : start + xs.flatten.length ∈ endpoints start xs := by
  induction xs generalizing start with
  | nil => simp [endpoints]
  | cons first more ih =>
    have last := ih (start+first.length)
    rw [List.flatten_cons,List.length_append,←Nat.add_assoc]
    exact .tail _ last

theorem all_iff (xs : List (List α)) : (∀ n ∈ endpoints 0 xs, n < cap) ↔ xs.flatten.length < cap := by
  constructor
  · intro h
    simpa using h _ (largest xs 0)
  · intro h n m
    have upper := (bounds xs m).2
    omega

end ViveProofs.CoreSyntax.Physical.Tables.Offsets
