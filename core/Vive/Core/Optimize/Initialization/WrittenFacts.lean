-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Initialization.Written

namespace Vive.Core.Initialization

namespace Written

def Normal (s : Written) (words : Nat) :=
  s.contiguous ≤ words ∧ ∀ i ∈ s.other, s.contiguous < i ∧ i < words

theorem Normal.empty : ({} : Written).Normal n := by simp [Normal]

theorem has (s : Written) (i : Nat) : s.contains i ↔ i < s.contiguous ∨ i ∈ s.other := by
  simp [contains,Std.HashSet.mem_iff_contains]

theorem Normal.bound (h : Normal s n) (hit : s.contains i) : i < n :=
  ((has s i).mp hit).elim (fun m => Nat.lt_of_lt_of_le m h.1) (fun m => (h.2 i m).2)

theorem extend_has (next : Nat) (other : Std.HashSet Nat) :
    (extend next other).contains i ↔ i < next ∨ i ∈ other := by
  fun_induction extend next other with
  | case1 n xs h ih =>
    rw [extend,dif_pos h]
    rw [ih,Std.HashSet.mem_erase]
    by_cases eq : n = i
    · simp [←eq,h]
    · simp only [beq_eq_false_iff_ne,ne_eq,eq,not_false_eq_true,true_and]
      have eq' : (i < n + 1) = (i < n) := propext (by omega)
      rw [eq']
  | case2 n xs h =>
    rw [extend,dif_neg h]
    exact has _ _

theorem extend_normal (n : Nat) (xs : Std.HashSet Nat) (bound : n ≤ words)
    (sparse : ∀ k ∈ xs, n ≤ k ∧ k < words) : Normal (extend n xs) words := by
  fun_induction extend n xs with
  | case1 n xs h ih =>
    rw [extend,dif_pos h]
    refine ih (sparse n h).2 ?_
    intro k hk
    obtain ⟨ne,old⟩ := Std.HashSet.mem_erase.mp hk
    have before := sparse k old
    simp only [beq_eq_false_iff_ne] at ne
    omega
  | case2 n xs h =>
    rw [extend,dif_neg h]
    refine ⟨bound,?_⟩
    intro k hk
    have ne : k ≠ n := by rintro rfl; contradiction
    have in_ := sparse k hk
    change n < k ∧ k < words
    omega

theorem write_has (s : Written) (j i : Nat) : (s.write j).contains i ↔ s.contains i ∨ i = j := by
  unfold write
  split
  · rw [has]
    constructor
    · exact Or.inl
    · rintro (h|rfl) <;> first | exact h | exact .inl (by assumption)
  split
  · simp only [has,Std.HashSet.mem_insert,beq_iff_eq,eq_comm (a := j)]
    simp [or_comm,or_left_comm,or_assoc]
  · rw [extend_has,has]
    have eq : (i < j+1) = (i < s.contiguous ∨ i = j) := propext (by omega)
    rw [eq]
    simp [or_comm,or_left_comm,or_assoc]

theorem Normal.write (valid : Normal s n) (inside : j < n) : Normal (s.write j) n := by
  unfold Written.write
  split
  · exact valid
  split
  · refine ⟨valid.1,?_⟩
    intro i hi
    rcases Std.HashSet.mem_insert.mp hi with same|before
    · cases beq_iff_eq.mp same; exact ⟨by assumption,inside⟩
    · exact valid.2 _ before
  · apply extend_normal _ _ inside
    intro k hk
    obtain ⟨above,below⟩ := valid.2 k hk
    omega

open Std.DHashMap.Internal in
private theorem list_eq (s : Std.HashSet Nat) :
    s.toList = (toListModel s.inner.inner.1.buckets).map Sigma.fst := by
  change s.inner.inner.1.keys = _
  rw [Raw.keys_eq_keys_toListModel, Std.Internal.List.keys_eq_map]

open Std.DHashMap.Internal in
private theorem reordered (s : Std.HashSet Nat) (f : Nat → Bool) :
    (s.filter f).toList.Perm (s.toList.filter f) := by
  rw [list_eq,list_eq,List.filter_map]
  exact (Raw₀.toListModel_filter (m := ⟨s.inner.inner.1,s.inner.inner.2.size_buckets_pos⟩)
    (f := fun a _ => f a)).map Sigma.fst

private theorem kept {s : Std.HashSet Nat} {f : Nat → Bool} : i ∈ s.filter f ↔ i ∈ s ∧ f i := by
  simpa only [Std.HashSet.mem_toList,List.mem_filter] using (reordered s f).mem_iff (a := i)

variable {a b s : Written}

private theorem held (h : a.contiguous ≤ b.contiguous) :
    ({a with other := a.other.filter b.contains} : Written).contains i ↔ a.contains i ∧ b.contains i := by
  simp only [has ({a with other := a.other.filter b.contains} : Written),has a,kept]
  by_cases hit : i < a.contiguous
  · have other := (has b _).mpr (.inl (Nat.lt_of_lt_of_le hit h))
    simp [hit,other]
  · simp [hit]

theorem meet_has (a b : Written) (i : Nat) : (a.meet b).contains i ↔ a.contains i ∧ b.contains i := by
  by_cases h : a.contiguous ≤ b.contiguous <;> simp only [meet,h,↓reduceIte]
  · exact held (by assumption)
  · exact (held (i := i) (show b.contiguous ≤ a.contiguous by omega)).trans and_comm

private theorem filter_normal (old : Normal a n) :
    ({a with other := a.other.filter f} : Written).Normal n :=
  ⟨old.1,fun i h => old.2 i (kept.mp h).1⟩

theorem Normal.meet (left : Normal a n) (right : Normal b n) : Normal (a.meet b) n := by
  by_cases h : a.contiguous ≤ b.contiguous <;> simp only [Written.meet,h,↓reduceIte]
  · exact filter_normal left
  · exact filter_normal right

private def cells (s : Written) := List.range s.contiguous ++ s.other.toList

private theorem cells_has : i ∈ cells s ↔ s.contains i := by
  simp [cells,has,Std.HashSet.mem_toList]

private theorem cells_length : (cells s).length = s.size := by
  simp [cells,size,Std.HashSet.length_toList]

private theorem Normal.distinct (h : s.Normal n) : (cells s).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨List.nodup_range,?_,?_⟩
  · simpa only [beq_eq_false_iff_ne] using Std.HashSet.distinct_toList (m := s.other)
  · intro x hx y hy
    have a := List.mem_range.mp hx
    have b := (h.2 y (Std.HashSet.mem_toList.mp hy)).1
    omega

private theorem count_le {xs ys : List Nat} (nodup : xs.Nodup) (h : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨unique,distinct⟩ := List.nodup_cons.mp nodup
    have first := h List.mem_cons_self
    have sub : xs ⊆ ys.erase i := by
      intro j hj
      have diff : j ≠ i := fun e => unique (e ▸ hj)
      exact (List.mem_erase_of_ne diff).mpr (h (List.mem_cons_of_mem _ hj))
    have rec_ := ih distinct sub
    rw [List.length_erase_of_mem first] at rec_
    have pos := List.length_pos_of_mem first
    simp only [List.length_cons]
    omega

private theorem covered {xs ys : List Nat} (nodup : xs.Nodup) (sub : xs ⊆ ys) (full : ys.length ≤ xs.length) :
    ys ⊆ xs := by
  intro j mem
  apply Classical.byContradiction
  intro absent
  have extra : j :: xs ⊆ ys := fun _ hit => (List.mem_cons.mp hit).elim (fun h => h ▸ mem) (fun h => sub h)
  have := count_le (List.nodup_cons.mpr ⟨absent,nodup⟩) extra
  simp only [List.length_cons] at this
  omega

theorem Normal.size_le (valid : s.Normal words) : s.size ≤ words := by
  have h : cells s ⊆ List.range words := fun _ m => List.mem_range.mpr (valid.bound (cells_has.mp m))
  simpa [cells_length] using count_le valid.distinct h

theorem Normal.full (valid : s.Normal words) (all : words ≤ s.size) (inside : i < words) : s.contains i := by
  have h : cells s ⊆ List.range words := fun _ m => List.mem_range.mpr (valid.bound (cells_has.mp m))
  exact cells_has.mp (covered valid.distinct h (by simpa [cells_length] using all) (List.mem_range.mpr inside))

/-- The worklist skips a revisit when its intersection has the old
    cardinality. Every member of the old set is then in the new set. -/
theorem absorbed (left : Normal a n) (right : Normal b n) (eq : (a.meet b).size = a.size) :
    a.contains i → b.contains i := by
  have sub : cells (a.meet b) ⊆ cells a := fun _ m => cells_has.mpr ((meet_has _ _ _).mp (cells_has.mp m)).1
  have hit : cells a ⊆ cells (a.meet b) :=
    covered (left.meet right).distinct sub (by simp [cells_length,eq])
  exact fun old => ((meet_has _ _ _).mp (cells_has.mp (hit (cells_has.mpr old)))).2

theorem Normal.unwritten (valid : s.Normal n) :
    ((List.range n).filter (!s.contains ·)).length = n-s.size := by
  let yes := (List.range n).filter s.contains
  have eq : ∀ i, i ∈ yes ↔ i ∈ cells s := by
    intro i
    simp only [yes,List.mem_filter,List.mem_range,cells_has]
    exact ⟨And.right,fun h => ⟨valid.bound h,h⟩⟩
  have nodup : yes.Nodup := List.nodup_range.filter _
  have a := count_le (ys := cells s) nodup (fun i h => (eq i).mp h)
  have b := count_le (ys := yes) valid.distinct (fun i h => (eq i).mpr h)
  have both := (List.filter_append_perm s.contains (List.range n)).length_eq
  rw [List.length_append,List.length_range] at both
  rw [cells_length] at a b
  unfold yes at a b
  omega

end Written

end Vive.Core.Initialization
