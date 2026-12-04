-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Order.Acyclic

/-! By-value dependency paths stay within the finite set of declared
    names. A non-well-founded node reaches a nonempty return path. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

/-- A nonempty path from a declared aggregate to a dependency. -/
inductive Path (e : TypeEnv) : String → String → Prop
  | one (edge : Dependency e y x) : Path e x y
  | via (edge : Dependency e y x) (rest : Path e y z) : Path e x z

theorem Path.then_ (p : Path e x y) (q : Path e y z) : Path e x z := by
  induction p with
  | one edge => exact .via edge q
  | via edge _ ih => exact .via edge (ih q)

def Cyclic (e : TypeEnv) (k : String) := ∃ v, Path e k v ∧ Path e v v

private theorem follow (a : Acc (Dependency e) k) (path : Path e k v) : Acc (Dependency e) v := by
  induction path with
  | one edge => exact a.inv edge
  | via edge _ ih => exact ih (a.inv edge)

private theorem avoids (a : Acc (Dependency e) k) : ¬Path e k k := by
  induction a with
  | intro k _ ih =>
    rintro (edge|⟨edge,tail⟩)
    · exact ih k edge (.one edge)
    · exact ih _ edge (tail.then_ (.one edge))

private theorem successor (bad : ¬Acc (Dependency e) k) : ∃ v, Dependency e v k ∧ ¬Acc (Dependency e) v := by
  apply Classical.byContradiction
  intro absent
  exact bad (.intro _ fun v edge => Classical.byContradiction fun missing => absent ⟨v,edge,missing⟩)

private theorem find_cycle (remaining : List String) (bad : ¬Acc (Dependency e) k)
    (trail : ∀ x, Vertex e x → x ∉ remaining → Path e x k) : Cyclic e k := by
  by_cases live : k ∈ remaining
  · obtain ⟨v,edge,open_⟩ := successor bad
    have extend : ∀ x, Vertex e x → x ∉ remaining.erase k → Path e x v := by
      intro x mem seen
      by_cases same : x = k
      · subst x
        exact .one edge
      · have old : x ∉ remaining := fun hit => seen ((List.mem_erase_of_ne same).mpr hit)
        exact (trail x mem old).then_ (.one edge)
    obtain ⟨z,route,loop⟩ := find_cycle (remaining.erase k) open_ extend
    exact ⟨z,.via edge route,loop⟩
  · have vertex_ : Vertex e k := Classical.byContradiction fun no => bad (acc_missing no)
    have loop := trail k vertex_ live
    exact ⟨k,loop,loop⟩
termination_by remaining.length
decreasing_by
  have := List.length_pos_of_mem live
  rw [List.length_erase_of_mem live]
  omega

theorem cyclic_iff : Cyclic e k ↔ ¬Acc (Dependency e) k := by
  constructor
  · rintro ⟨_,route,loop⟩ acc
    exact avoids (follow acc route) loop
  · intro missing
    exact find_cycle (names e) missing (fun _ key old => (old ((vertex _).mpr key)).elim)

theorem wellFounded_iff : WellFounded (Dependency e) ↔ ∀ n, ¬Path e n n := by
  constructor
  · exact fun wf k => avoids (wf.apply k)
  · intro free
    constructor
    intro k
    apply Classical.byContradiction
    intro no
    obtain ⟨n,_,loop⟩ := cyclic_iff.mpr no
    exact free n loop

theorem acyclic_iff (nd : Distinct e) :
    (∃ layouts, layoutValues e = .ok layouts) ↔ Admissible e ∧ ∀ n, ¬Path e n n := by
  rw [values_iff nd,wellFounded_iff]

end ViveProofs.Surface.Layout.Order
