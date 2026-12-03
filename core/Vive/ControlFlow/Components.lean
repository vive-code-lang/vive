-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Forest.Layers
import Vive.ControlFlow.Forest.Transpose

/-! The component reader succeeds exactly on a graph of in-range
    vertices. It emits each vertex once. The reverse traversal puts
    every inter-component edge strictly forward in discovery order. -/
namespace Vive.ControlFlow

open Forest

private theorem exact_vertices {xs ys : List Nat} (unique : xs.Nodup) (covered : xs ⊆ ys)
    (count : ys.length ≤ xs.length) : ys.Perm xs := by
  induction xs generalizing ys with
  | nil => simp at count; subst ys; exact .nil
  | cons x xs ih =>
    have hx := covered List.mem_cons_self
    obtain ⟨absent,uniq⟩ := List.nodup_cons.mp unique
    have rest : xs ⊆ ys.erase x := by
      intro y mem
      have other : y ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne other).mpr (covered (List.mem_cons_of_mem _ mem))
    have n : (ys.erase x).length ≤ xs.length := by
      rw [List.length_erase_of_mem hx]
      simp only [List.length_cons] at count
      omega
    exact (List.perm_cons_erase hx).trans (.cons x (ih uniq rest n))

structure Components (edges : Graph) (groups : Trees) : Prop where
  valid : Valid edges
  vertices : groups.flatten.Perm (List.range edges.size)
  count : groups.length ≤ edges.size
  sorted : Ordered (transpose edges) groups

theorem components (run : components? edges = some groups) : Components edges groups := by
  cases left : finishForest edges (List.range edges.size) <;> simp only [components?,left,bind,Option.bind] at run <;> try contradiction
  have one := partition left
  have two := partition run
  have complete : List.range edges.size ⊆ groups.flatten := fun _ m => two.covered (one.covered m)
  refine ⟨?_,exact_vertices List.nodup_range complete (by simpa using two.entries),
    Nat.le_trans two.layers one.entries,two.ordered⟩
  intro v hi w edge
  exact one.inside _ (one.ordered.edge (one.covered (List.mem_range.mpr hi)) edge).1

theorem components_iff : (components? edges).isSome ↔ Valid edges := by
  constructor
  · intro ok
    obtain ⟨gs,run⟩ := Option.isSome_iff_exists.mp ok
    exact (components run).valid
  intro valid
  obtain ⟨gs,run⟩ := Option.isSome_iff_exists.mp
    (succeeds (roots := List.range edges.size) valid (fun _ m => List.mem_range.mp m))
  simp only [components?,run,bind,Option.bind]
  exact succeeds (reverse_valid edges) (by simpa using (partition run).inside)

namespace Components

theorem has (spec : Components graph gs) : v ∈ gs.flatten ↔ v < graph.size :=
  spec.vertices.mem_iff.trans List.mem_range

theorem before (spec : Components graph gs) (src : v < graph.size) (arc : w ∈ graph[v]!) :
    level gs w ≤ level gs v := by
  have bound := spec.valid v src w arc
  exact (spec.sorted.edge (spec.has.mpr bound) ((reversed bound).mpr ⟨src,arc⟩)).2

/-- Groups are stored in reverse discovery order. -/
def rank (gs : Trees) (pc : Nat) := gs.length - level gs pc

theorem rank_le (spec : Components graph gs) (pc : Nat) : rank gs pc ≤ graph.size :=
  Nat.le_trans (Nat.sub_le ..) spec.count

theorem monotone (spec : Components graph gs) (src : v < graph.size) (arc : w ∈ graph[v]!) :
    rank gs v ≤ rank gs w := by
  have := spec.before src arc
  unfold rank
  omega

theorem increasing (spec : Components graph gs) (src : v < graph.size) (arc : w ∈ graph[v]!)
    (cross : level gs v ≠ level gs w) : rank gs v < rank gs w := by
  have := spec.before src arc
  have top := level_bound (spec.has.mpr src)
  unfold rank
  omega

end Components

end Vive.ControlFlow
