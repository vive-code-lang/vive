-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Headers

/-! In a package exit, the live names occur once each. The payload
mentions exactly those names. This condition concerns membership rather
than positional equality of the two arrays. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token)
open Vive.Surface.Parser (covers)
open Std (HashSet)

def spellings (names : Array Token) := names.toList.map (·.text)

def Covers (live payload : Array Token) : Prop :=
  (spellings live).Nodup ∧ ∀ k, k ∈ spellings live ↔ k ∈ spellings payload

private theorem perm_of_size {xs ys : List String} (unique_ : xs.Nodup) (sub : xs ⊆ ys)
    (bound : ys.length ≤ xs.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => simpa using bound
  | cons x xs ih =>
    obtain ⟨fresh,unique_⟩ := List.nodup_cons.mp unique_
    have rearranged := List.perm_cons_erase (sub (List.mem_cons_self (a := x)))
    have subset : xs ⊆ ys.erase x := by
      intro k hk
      have mem := rearranged.mem_iff.mp (sub (List.mem_cons_of_mem x hk))
      rcases List.mem_cons.mp mem with rfl | found
      · exact (fresh hk).elim
      · exact found
    have eq := rearranged.length_eq
    have smaller : (ys.erase x).length ≤ xs.length := by simp at eq bound; omega
    exact ((ih unique_ subset smaller).cons x).trans rearranged.symm

@[local simp] private theorem mem_set {s : HashSet String} : s.contains k ↔ k ∈ s := Iff.rfl

@[local simp] private theorem mem_ofList {xs : List String} : k ∈ HashSet.ofList xs ↔ k ∈ xs := by
  rw [← mem_set, HashSet.contains_ofList, List.contains_iff_mem]

private theorem nodup_set (s : HashSet String) : s.toList.Nodup := by
  simpa [List.Nodup] using s.distinct_toList

private theorem eq_size {xs : List String} : (HashSet.ofList xs).size = xs.length ↔ xs.Nodup := by
  constructor
  · intro len
    have sub : (HashSet.ofList xs).toList ⊆ xs := by simp [List.subset_def]
    exact (perm_of_size (nodup_set _) sub (by simp [len])).nodup (nodup_set _)
  · intro distinct_
    apply HashSet.size_ofList
    simpa [List.Nodup] using distinct_

private theorem same_keys (l r : HashSet String) :
    l.size = r.size ∧ (∀ k, k ∈ r → k ∈ l) ↔ (∀ k, k ∈ l ↔ k ∈ r) := by
  have rearrange (a b : HashSet String) (le : b.size ≤ a.size) (sub : ∀ k, k ∈ a → k ∈ b) :
      a.toList.Perm b.toList :=
    perm_of_size (nodup_set a) (by intro k; simpa using sub k) (by simpa)
  constructor
  · rintro ⟨eq,sub⟩ k
    have perm := rearrange r l (Nat.le_of_eq eq) sub
    simpa using perm.symm.mem_iff (a := k)
  · intro e
    have sub := fun k => (e k).mpr
    refine ⟨?_,sub⟩
    rcases Nat.le_total l.size r.size with le | ge
    · simpa using (rearrange r l le sub).symm.length_eq
    · simpa using (rearrange l r ge (fun k => (e k).mp)).length_eq

theorem covers_iff : covers live payload ↔ Covers live payload := by
  let xs := spellings live
  let ys := spellings payload
  let a := HashSet.ofList xs
  let b := HashSet.ofList ys
  have sub : payload.all (fun t => a.contains t.text) ↔ ∀ k, k ∈ b → k ∈ a := by
    rw [← Array.all_toList, List.all_eq_true]
    simp [b,ys,spellings]
  have len : live.size = xs.length := by simp [xs,spellings]
  change (a.size == live.size && a.size == b.size && payload.all (fun t => a.contains t.text)) = true ↔ _
  simp only [Bool.and_eq_true,beq_iff_eq,len,sub,and_assoc,same_keys]
  simp [a,b,eq_size,Covers,xs,ys]

end ViveProofs.Parser.Declarations
