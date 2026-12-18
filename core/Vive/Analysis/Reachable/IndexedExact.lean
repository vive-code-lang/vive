-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Frontier
import Vive.Analysis.Reachable.Indexed

namespace Vive.Analysis.Reachable

variable {α γ : Type} [BEq α] [Hashable α] [LawfulBEq α] [Adjacency γ α]

/-- A path starts at any key satisfying the seed predicate. -/
inductive Path (deps : γ) (seed : α → Prop) : α → Prop
  | start : seed x → Path deps seed x
  | follow : Path deps seed x → y ∈ Adjacency.next deps x → Path deps seed y

private abbrev Edges (deps : γ) (v : α) := Except.ok (ε := String) (Adjacency.next deps v)

private theorem finish (deps : γ) (seen : Std.HashSet α) (todo : List α)
    (s : Frontier roots (Edges deps) (· ∈ seen) todo) :
    Frontier roots (Edges deps) (· ∈ visit deps seen todo) [] := by
  fun_induction visit deps seen todo with
  | case1 => rw [visit]; exact s
  | case2 _ _ _ hit ih =>
    rw [visit,if_pos hit]
    exact ih (s.skip (Std.HashSet.mem_iff_contains.mpr hit))
  | case3 _ _ _ fresh ih =>
    rw [visit,if_neg fresh]
    apply ih
    apply s.visit rfl
    · intro x; rw [Std.HashSet.mem_insert,beq_iff_eq,eq_comm]
    · simp [List.reverseAux_eq]

/-- Membership agrees with reachability using the index’s original edge order. -/
theorem visit_reach (deps : γ) (roots : List α) (v : α) :
    v ∈ visit deps {} roots ↔ Reach roots (fun x => .ok (Adjacency.next deps x)) v :=
  (finish deps {} roots (Frontier.start (by simp))).done.1 v

/-- With no prior visits, the resulting set is exactly the graph closure. -/
theorem visit_exact (deps : γ) (roots : List α) (v : α) :
    (visit deps {} roots).contains v ↔ Path deps (· ∈ roots) v := by
  rw [← Std.HashSet.mem_iff_contains,visit_reach]
  constructor <;> intro h
  · induction h with
    | root mem => exact .start mem
    | step _ called link ih => exact .follow ih ((Except.ok.inj called).symm ▸ link)
  · induction h with
    | start mem => exact .root mem
    | follow _ link ih => exact .step ih rfl link

end Vive.Analysis.Reachable
