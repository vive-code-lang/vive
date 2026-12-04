-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Order.Index

/-! Remaining edges count occurrences whose child lacks a layout.
    Installing a child removes exactly its occurrences. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

def Dependency (e : TypeEnv) (child parent : String) := child ∈ deps e parent

private theorem no_result (t : Ty) (h : x ∈ leaves t) : x ≠ .result a b := by
  induction t with
  | result _ _ p q =>
    rw [leaves,Array.mem_append] at h
    exact h.elim p q
  | _ => simp [leaves] at h; simp [h]

theorem Dependency.vertex (d : Dependency e child parent) : Vertex e child := by
  obtain ⟨t,filtered,rfl⟩ := List.mem_map.mp d
  obtain ⟨mem,kind⟩ := List.mem_filter.mp filtered
  obtain ⟨field,_,leaf⟩ := Array.mem_flatMap.mp (Array.mem_toList.mp mem)
  cases t with
  | result _ _ => exact (no_result field leaf rfl).elim
  | named n => simpa [aggregate,TypeEnv.isRecord,TypeEnv.isOutcome,Ty.spelling,Vertex,Std.HashMap.mem_iff_contains] using kind
  | _ => cases kind

theorem absent_deps (ne : ¬Vertex e n) : deps e n = [] := by
  have rec_ : n ∉ e.records := fun h => ne (.inl h)
  have sum : n ∉ e.sums := fun h => ne (.inr h)
  have no : e.records.contains n = false := by simpa [Std.HashMap.mem_iff_contains] using rec_
  simp [deps,targets,children,members,TypeEnv.isRecord,TypeEnv.alternatives,no,
    Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_eq_none sum]

def missing (ls : LayoutTable) (ks : List String) := ks.countP fun k => !ls.contains k

def debt (e : TypeEnv) (ls : LayoutTable) (k : String) := missing ls (deps e k)

theorem missing_empty (xs) : missing {} xs = xs.length := by
  unfold missing
  simp

theorem debt_free : debt e ls k = 0 ↔ ∀ child, Dependency e child k → child ∈ ls := by
  simp [debt,missing,List.countP_eq_zero,Dependency,Std.HashMap.mem_iff_contains]

theorem missing_insert (fresh : n ∉ ls) (ks : List String) (v) :
    missing (ls.insert n v) ks + ks.count n = missing ls ks := by
  have no : ls.contains n = false := by simpa [Std.HashMap.mem_iff_contains] using fresh
  unfold missing
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.countP_cons,List.countP_cons,List.count_cons,Std.HashMap.contains_insert]
    by_cases eq : k = n
    · subst k
      simp [no] at ih ⊢
      omega
    · have b : (n == k) = false := by simp [Ne.symm eq]
      simp [eq,b] at ih ⊢
      omega

theorem once_iff (xs : List String) : xs.Nodup ↔ ∀ k, xs.count k ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons,ih]
    constructor
    · rintro ⟨no,rest⟩ k
      by_cases eq : x = k
      · subst k; simp [List.count_eq_zero.mpr no]
      · simpa [List.count_cons,eq] using rest k
    · intro all
      have head := all x
      rw [List.count_cons_self] at head
      refine ⟨List.count_eq_zero.mp (by omega),?_⟩
      intro k
      have one := all k
      rw [List.count_cons] at one
      omega

theorem count_one {xs : List String} (unique : xs.Nodup) (mem : k ∈ xs) : xs.count k = 1 := by
  have := (once_iff xs).mp unique k
  have := List.count_pos_iff.mpr mem
  omega

def Distinct (e : TypeEnv) := (names e).Nodup

theorem Indexed.links_eq (h : Indexed e idx) (unique : Distinct e) (mem : Vertex e k) :
    count idx.parents child k = (deps e k).count child := by
  rw [h.links,count_one unique ((vertex _).mpr mem),Nat.one_mul]

end ViveProofs.Surface.Layout.Order
