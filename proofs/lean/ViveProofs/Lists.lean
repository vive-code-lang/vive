-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! Expansion, coverage and first-match lookup for named rows. -/
namespace ViveProofs.Lists

/-- Each step appends its output after the rows already read. -/
theorem folded {step : σ → α → σ} {read : σ → List β} {emit : α → List β}
    (shape : ∀ out c, read (step out c) = read out ++ emit c) (xs : List α) (out : σ) :
    read (xs.foldl step out) = read out ++ xs.flatMap emit := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih => simp [ih,shape,List.append_assoc]

/-- Appending each group directly preserves source and member order. -/
theorem append_groups (xs : Array α) (f : α → List β) :
    xs.foldl (fun (out : Array β) x => out ++ f x) (Array.mkEmpty xs.size) = (xs.toList.flatMap f).toArray := by
  change xs.foldl (fun (out : Array β) x => (f x).foldl Array.push out) _ = _
  rw [←Array.foldl_toList,←List.foldl_map (f := f),←List.foldl_flatten]
  simp [List.flatMap,Array.mkEmpty]

/-- Covering a duplicate-free list with no more entries leaves room for
    exactly one occurrence of every element. No equality test is needed. -/
theorem perm_of_bounded_subset {xs ys : List α} (distinct : xs.Nodup) (sub : xs ⊆ ys)
    (size : ys.length ≤ xs.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => simpa using size
  | cons x tail ih =>
    obtain ⟨left,right,rfl⟩ := List.append_of_mem (sub (List.mem_cons_self ..))
    have incl : tail ⊆ left ++ right := by
      intro a mem
      have other : a ≠ x := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ mem)
      have present := sub (List.mem_cons_of_mem x mem)
      simpa [other] using present
    have length : (left ++ right).length ≤ tail.length := by
      simp only [List.length_append,List.length_cons] at size ⊢
      omega
    exact ((ih (List.nodup_cons.mp distinct).2 incl length).cons x).trans List.perm_middle.symm

theorem lookup_mem [BEq α] [LawfulBEq α] {xs : List (α × β)} (hit : xs.lookup k = some v) : (k,v) ∈ xs := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  simp

/-- Distinct keys make lookup agree with membership in either order. -/
theorem lookup_iff [BEq α] [LawfulBEq α] {xs : List (α × β)} (keys : (xs.map Prod.fst).Nodup) :
    xs.lookup name = some v ↔ (name,v) ∈ xs := by
  induction xs with
  | nil => simp
  | cons row xs ih =>
    obtain ⟨k,item⟩ := row
    rw [List.map_cons,List.nodup_cons] at keys
    by_cases hit : name = k
    · have absent : (k,v) ∉ xs := fun m => keys.1 (List.mem_map.mpr ⟨_,m,rfl⟩)
      simp [List.lookup,hit,absent,eq_comm]
    · have skip : (name == k) = false := by simp [hit]
      simp [List.lookup,hit,skip,ih keys.2]

theorem extract_drop (xs : Array α) (start : Nat) :
    (xs.extract start xs.size).toList = xs.toList.drop start := by simp [List.take_of_length_le]

/-- Read the remaining rows from the current array index. -/
theorem foldlM_drop [Monad m] (xs : Array α) (start : Nat) (f : σ → α → m σ) (init : σ) :
    xs.foldlM f init (start := start) = (xs.toList.drop start).foldlM f init := by
  rw [Array.foldlM_start_stop,←Array.foldlM_toList,extract_drop]

/-- Fuse a checked projection and a pure left fold, preserving the first error. -/
theorem foldlM_mapM (ws : List α) (describe : α → Except ε β) (add : σ → β → σ) (start : σ) :
    (ws.foldlM (fun s w => return add s (← describe w)) start : Except ε σ) =
      (do return (← ws.mapM describe).foldl add start) := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldlM_cons,List.mapM_cons,ih]
    cases describe w <;> cases ws.mapM describe <;> rfl

end ViveProofs.Lists
