-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceLoans.Counts
import Vive.Core.Check.PlaceLoans.Paths

/-! Two different active slots at the same address count separately.
    A descendant increases the subtree count beyond the query slot’s
    own loans, and an ancestor’s label occurs on the query path. -/
namespace Vive.Core.Check.PlaceLoans
variable {ps : Places} {i j : Nat} {slots : Array Slot} {state : Array SlotState}

private theorem contributes (apart : i ≠ j) (sub : ps.label i ∈ ps.path j) (v : Slot) (parents : List Nat) :
    weight (some ps) v parents (.slot false) i + weight (some ps) v parents (.slot false) j ≤
    weight (some ps) v parents .subtree (ps.label i) := by
  have one (p : Nat) : [p].count i + [p].count j ≤ (ps.path p).count (ps.label i) := by
    by_cases left : p = i
    · subst p
      have pos := List.count_pos_iff.mpr (ps.present i)
      simpa [apart] using pos
    by_cases right : p = j
    · subst p
      have pos := List.count_pos_iff.mpr sub
      simpa [Ne.symm apart] using pos
    simp [left,right]
  induction parents with
  | nil => simp [weight]
  | cons p xs ih =>
    have first := one p
    rw [weight_cons,weight_cons,weight_cons]
    simp only [labels,Option.elim_some]
    omega

private theorem groups {read : Contents} (apart : i ≠ j) (sub : ps.label i ∈ ps.path j) (n : Nat) :
    mass (some ps) slots read (.slot false) i n + mass (some ps) slots read (.slot false) j n ≤
    mass (some ps) slots read .subtree (ps.label i) n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have current := contributes apart sub slots[n]! (read n).parents
    simp only [mass]
    omega

private theorem Indexed.value (h : Indexed loans places slots state) (ex key) :
    (loans.table ex).getD key 0 = mass places slots (state[·]!) ex key state.size := by
  rw [Std.HashMap.getD_eq_getD_getElem?,h ex key,getD_stored]

theorem Indexed.overlap (set : Indexed loans (some ps) slots state)
    (held : j ∈ state[k]!.parents) (hk : k < state.size) (touch : ps.overlaps i j) : loans.overlaps ps i := by
  obtain ⟨apart,related⟩ := ps.related touch
  have below (sub : ps.label i ∈ ps.path j) : loans.subtrees.getD (ps.label i) 0 > loans.roots.getD i 0 := by
    have pos : mass (some ps) slots (state[·]!) (.slot false) j state.size ≠ 0 :=
      mass_positive.mpr ⟨k,hk,j,held,List.mem_cons_self⟩
    have sum := groups (slots:=slots) (read:=(state[·]!)) apart sub state.size
    change (loans.table .subtree).getD _ _ > (loans.table (.slot false)).getD _ _
    rw [set.value,set.value]
    omega
  apply Bool.or_eq_true_iff.mpr
  rcases related with sub | sup
  · exact .inl (decide_eq_true (below sub))
  by_cases same : ps.label i = ps.label j
  · exact .inl (decide_eq_true (below (same.symm ▸ ps.present j)))
  right
  have prev : ps.label j ∈ (ps.path i).tail := by
    unfold Places.label at same
    cases path : ps.path i <;> rw [path] at sup same
    · contradiction
    exact (List.mem_cons.mp sup).resolve_left (Ne.symm same)
  exact List.any_eq_true.mpr ⟨_,prev,(set.member (ex:=.home)).mpr ⟨k,hk,j,held,List.mem_cons_self⟩⟩

end Vive.Core.Check.PlaceLoans
