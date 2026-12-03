-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap

/-! A call can restore several fresh byte descriptors to one slot.
    Return order makes the final such formal visible to the caller. -/
namespace Vive.Core.Check.ResultSlots

private def record (destination : α → Option Nat) (writes : Std.HashMap Nat Nat) (arg : α × Nat) :=
  match destination arg.1 with
  | some i => writes.insert i arg.2
  | none => writes

def latest (destination : α → Option Nat) (rows : List (α × Nat)) :=
  rows.foldl (record destination) {}

def overridden (writes : Std.HashMap Nat Nat) (i pos : Nat) := writes.getD i pos != pos

def Selects (d : α → Option Nat) (xs : List α) (i pos : Nat) := (xs[pos]?).bind d = some i

theorem Selects.inside (h : Selects d xs i pos) : pos < xs.length := by
  obtain ⟨_,at_,_⟩ := Option.bind_eq_some.mp h
  exact (List.getElem?_eq_some_iff.mp at_).1

private theorem append (d : α → Option Nat) (xs : List α) (x : α) :
    latest d (xs ++ [x]).zipIdx = record d (latest d xs.zipIdx) (x,xs.length) := by
  simp [latest,List.zipIdx_append]

private theorem record_at (d : α → Option Nat) (x : α) (k : Nat) (i : Nat) :
    (record d writes (x,k))[i]? = if d x = some i then some k else writes[i]? := by
  unfold record
  cases d x
  · simp
  rename_i j
  by_cases same : j = i <;> simp [Std.HashMap.getElem?_insert,same]

private theorem snoc {p : List α → Prop} (nil : p [])
    (append_singleton : ∀ xs x, p xs → p (xs ++ [x])) (xs : List α) : p xs := by
  have rev (ys : List α) : p ys.reverse := by
    induction ys with
    | nil => exact nil
    | cons x xs ih => rw [List.reverse_cons]; exact append_singleton _ _ ih
  simpa using rev xs.reverse

theorem selected {d : α → Option Nat} (hit : Selects d xs i pos) :
    ∃ k, pos ≤ k ∧ (latest d xs.zipIdx)[i]? = some k ∧ Selects d xs i k := by
  induction xs using snoc with
  | nil => contradiction
  | append_singleton xs x ih =>
    have bound := hit.inside
    simp only [List.length_append,List.length_singleton] at bound
    rw [append,record_at]
    by_cases same : d x = some i
    · refine ⟨xs.length,by omega,by simp [same],?_⟩
      simp [Selects,same]
    have before : pos < xs.length := by
      apply Decidable.byContradiction
      intro ne
      have eq : pos = xs.length := by omega
      simp [Selects,eq,same] at hit
    obtain ⟨k,le,here,loc⟩ := ih (by simpa [Selects,List.getElem?_append_left before] using hit)
    refine ⟨k,le,by simp [same,here],?_⟩
    simpa [Selects,List.getElem?_append_left loc.inside] using loc

/-- The actual staging predicate selects a position exactly when a
    later formal in the call restores the same result slot. -/
theorem overridden_iff {d : α → Option Nat} (hit : Selects d xs i pos) :
    overridden (latest d xs.zipIdx) i pos ↔ ∃ k, pos < k ∧ Selects d xs i k := by
  obtain ⟨k,le,here,loc⟩ := selected hit
  simp only [overridden,Std.HashMap.getD_eq_getD_getElem?,here,Option.getD_some,bne_iff_ne]
  constructor
  · exact fun h => ⟨k,by omega,loc⟩
  rintro ⟨n,gt,sel⟩
  obtain ⟨j,bound,found,_⟩ := selected sel
  cases Option.some.inj (here.symm.trans found)
  omega

end Vive.Core.Check.ResultSlots
