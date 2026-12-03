-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.TypeGraph

/-! The types of a public package are the transitive closure of
    its root names under record fields and sum payloads. -/
namespace ViveProofs.Inference.Package.Nominal
open Vive.Surface Vive.Surface.Package

open Std (HashMap HashSet)
open TypeGraph (visit)

abbrev Catalog := HashMap String Decl

inductive Reachable (types : Catalog) (roots : List String) : String → Prop
  | root (start : n ∈ roots) : Reachable types roots n
  | child (parent : Reachable types roots n) (found : types[n]? = some d)
      (field : k ∈ declChildren d) : Reachable types roots k

variable {types : Catalog} {seen out : HashSet String} {name : String} {rest : List String}

private structure Covers (types : Catalog) (seen : HashSet String) (next : List String) (out : HashSet String) : Prop where
  old : ∀ n ∈ seen, n ∈ out
  todo : ∀ n ∈ next, n ∈ out
  edge : ∀ (n : String) d, n ∈ out → n ∉ seen → types[n]? = some d → ∀ k ∈ declChildren d, k ∈ out

private theorem Covers.back (after : Covers types (seen.insert name) (children ++ rest) out)
    (link : ∀ d, types[name]? = some d → declChildren d = children) :
    Covers types seen (name :: rest) out := by
  refine ⟨fun n h => after.old n (by simp [h]),?_,?_⟩
  · intro n h
    rcases List.mem_cons.mp h with rfl|h
    · exact after.old n (by simp)
    · exact after.todo n (List.mem_append_right _ h)
  · intro n d mem fresh found k child
    by_cases same : name = n
    · subst n
      rw [link d found] at child
      exact after.todo k (List.mem_append_left _ child)
    · exact after.edge n d mem (by simp [same,fresh]) found k child

private theorem covers (types : Catalog) (seen : HashSet String) (next : List String) :
    Covers types seen next (visit types seen next) := by
  fun_induction visit <;> rw [visit] <;> try simp only [*, if_true, if_false, Bool.false_eq_true]
  · exact ⟨fun _ h => h,by simp,fun _ _ h no => (no h).elim⟩
  · rename_i seen n rest old ih
    refine ⟨ih.old,?_,ih.edge⟩
    intro k mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ih.old k (HashSet.mem_iff_contains.mpr old)
    · exact ih.todo k mem
  · rename_i seen n rest _ ih
    exact ih.back (by intro d hit; simp [TypeGraph.children,hit])

private theorem reached (types : Catalog) (roots : List String) (seen : HashSet String) (next : List String)
    (old : ∀ n ∈ seen, Reachable types roots n) (todo : ∀ n ∈ next, Reachable types roots n) :
    ∀ k ∈ visit types seen next, Reachable types roots k := by
  fun_induction visit <;> rw [visit] <;> try simp only [*, if_true, if_false, Bool.false_eq_true]
  · exact old
  · rename_i seen n rest _ ih
    exact ih old (fun _ h => todo _ (by simp [h]))
  · rename_i seen n rest _ ih
    have parent := todo n (by simp)
    refine ih ?_ ?_
    · simpa [HashSet.mem_insert,or_imp,forall_and] using And.intro parent old
    · intro k mem
      rcases List.mem_append.mp mem with child|h
      · unfold TypeGraph.children at child
        split at child
        · exact .child parent (by assumption) child
        · cases child
      · exact todo k (by simp [h])

/-- Worklist order and repeated references do not affect membership. -/
theorem visit_iff (types : Catalog) (roots : List String) : n ∈ visit types {} roots ↔ Reachable types roots n := by
  constructor
  · exact reached types roots {} roots (by simp) (fun _ h => .root h) n
  · intro path
    have all := covers types {} roots
    induction path with
    | root h => exact all.todo _ h
    | child _ found edge ih => exact all.edge _ _ ih (by simp) found _ edge

end ViveProofs.Inference.Package.Nominal
