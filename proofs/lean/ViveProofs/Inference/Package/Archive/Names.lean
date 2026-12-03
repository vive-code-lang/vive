-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface

/-! The logical archive orders the distinct scheme names by their
    spelling. Interfaces with the same scheme keys have exactly
    the same ordered names, regardless of collection order. -/

namespace ViveProofs.Inference.Package.Archive

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Interface SourceScheme)

def names (m : Interface) := (m.schemes.toList.map Prod.fst).mergeSort

def textAt (m : Interface) (name : String) := (m.schemes[name]?).map SourceScheme.source

theorem names_iff (m : Interface) (n : String) : n ∈ names m ↔ n ∈ m.schemes := by
  simp only [names,List.mem_mergeSort,List.mem_map,Prod.exists,Std.HashMap.mem_toList_iff_getElem?_eq_some]
  simp [← Option.isSome_iff_exists]

theorem text_iff (m : Interface) (n : String) : (textAt m n).isSome ↔ n ∈ names m := by
  rw [names_iff]; simp [textAt]

theorem unique (m : Interface) : (names m).Nodup := by
  apply (List.mergeSort_perm ..).symm.nodup
  simpa [List.Nodup,List.pairwise_map] using Std.HashMap.distinct_keys (m := m.schemes)

private def before (x y : String) := decide (x ≤ y)

theorem sorted (m : Interface) : (names m).Pairwise (· ≤ ·) := by
  have trans_ (a b c) : before a b → before b c → before a c := by
    simp only [before,decide_eq_true_eq]
    exact String.le_trans
  have total (a b) : (before a b || before b a) = true := by simpa [before] using String.le_total a b
  simpa only [names,before,decide_eq_true_eq] using
    List.sorted_mergeSort trans_ total (m.schemes.toList.map Prod.fst)

private theorem count {xs : List String} (unique_ : xs.Nodup) (key : String) :
    xs.count key = if key ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp unique_
    by_cases eq : key = x
    · subst key; simp [ih nd,no]
    · simp [List.count_cons,eq,Ne.symm eq,ih nd]

theorem same_names (m n : Interface) (keys : ∀ k, k ∈ m.schemes ↔ k ∈ n.schemes) : names m = names n := by
  have perm : (names m).Perm (names n) := by
    apply List.perm_iff_count.mpr
    intro k
    simp only [count (unique _),names_iff,keys]
  exact perm.eq_of_sorted (fun _ _ _ _ => String.le_antisymm) (sorted m) (sorted n)

theorem stored {m : Interface} {n : String} (hit : m.schemes[n]? = some t) : m.schemes[n]! = t := by
  simp [Std.HashMap.getElem!_eq_getD_default,Std.HashMap.getD_eq_getD_getElem?,hit]

end ViveProofs.Inference.Package.Archive
