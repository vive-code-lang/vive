-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Observation

namespace ViveProofs.Scheduling.Scope
open Vive.Surface

open Vive.Surface.Elaboration ViveProofs.Parser Std

abbrev Pending := HashSet String

def Same (p q : Pending) : Prop := ∀ x, x ∈ p ↔ x ∈ q

private theorem all_iff (s : Pending) (p : String → Bool) :
    s.all p ↔ ∀ x ∈ s, p x := by
  unfold HashSet.all
  rw [HashSet.forIn_eq_forIn_toList]
  simp only [← HashSet.mem_toList]
  generalize s.toList = xs
  induction xs with
  | nil => simp [Id.run]
  | cons x xs ih =>
    rw [List.forIn_cons]
    cases h : p x <;> simp_all [Id.run]

private theorem cover {xs ys : List α} [DecidableEq α] (distinct : xs.Nodup)
    (length : xs.length = ys.length) (sub : ∀ x ∈ xs, x ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    have has := sub x (by simp)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have len : xs.length = (ys.erase x).length := by simp [has,←length]
    have rest := ih tail len (fun y mem => (List.mem_erase_of_ne (show y ≠ x from fun eq => fresh (eq ▸ mem))).mpr
      (sub y (by simp [mem])))
    exact (rest.cons x).trans (List.perm_cons_erase has).symm

private theorem covered {xs ys : Pending} (size : xs.size = ys.size) (sub : ∀ x ∈ xs, ys.contains x) :
    Same xs ys := by
  have unique := xs.distinct_toList
  simp only [beq_eq_false_iff_ne] at unique
  have perm := cover unique (ys := ys.toList) (by simpa using size) (by simpa [HashSet.mem_iff_contains] using sub)
  exact fun x => by simpa using perm.mem_iff (a := x)

/-- The branch reconciliation check is exact equality of live names
    independent of the hash set's internal layout. -/
theorem samePending_iff {x : Unit} : Reads (samePending site prior) s x t ↔ Same prior s.pending ∧ s = t := by
  cases x
  rw [pending_iff,all_iff]
  constructor
  · exact fun ⟨len,sub,eq⟩ => ⟨covered len sub,eq⟩
  · rintro ⟨same,eq⟩
    exact ⟨(HashSet.Equiv.of_forall_mem_iff same).size_eq,fun x mem => (same x).mp mem,eq⟩

end ViveProofs.Scheduling.Scope
