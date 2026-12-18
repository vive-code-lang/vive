-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold

namespace Vive.Analysis.Reachable

/-- The worklist covers the roots and all children of marked vertices.
    Every listed or marked vertex originated on a path from a root. -/
structure Frontier (roots : List α) (next : α → Except String (List α))
    (marked : α → Prop) (todo : List α) : Prop where
  entries : ∀ x ∈ roots, marked x ∨ x ∈ todo
  path : ∀ x, marked x ∨ x ∈ todo → Reach roots next x
  expanded : ∀ x, marked x → ∃ cs, next x = .ok cs ∧ ∀ y ∈ cs, marked y ∨ y ∈ todo

namespace Frontier

variable {roots rest : List α} {next : α → Except String (List α)} {marked after : α → Prop}

theorem start (empty : ∀ x, ¬marked x) : Frontier roots next marked roots :=
  ⟨fun _ h => .inr h, fun x h => .root (h.resolve_left (empty x)), fun x h => (empty x h).elim⟩

theorem skip (s : Frontier roots next marked (n::rest)) (hit : marked n) :
    Frontier roots next marked rest := by
  have same (x : α) : (marked x ∨ x ∈ n::rest) ↔ marked x ∨ x ∈ rest := by
    by_cases eq : x = n <;> simp [eq,hit]
  obtain ⟨a,b,c⟩ := s
  simp only [same] at a b c
  exact ⟨a,b,c⟩

/-- Only membership of the scheduled children matters, so a walk may push
    children in either order. -/
theorem visit (s : Frontier roots next marked (n::rest)) (edge : next n = .ok cs)
    (mark : ∀ x, after x ↔ x = n ∨ marked x) {todo : List α}
    (schedule : ∀ x, x ∈ todo ↔ x ∈ cs ∨ x ∈ rest) : Frontier roots next after todo := by
  have more (x : α) : (after x ∨ x ∈ todo) ↔ (marked x ∨ x ∈ n::rest) ∨ x ∈ cs := by
    rw [mark,List.mem_cons,schedule]
    simp only [or_assoc,or_comm,or_left_comm]
  have active := s.path n (.inr List.mem_cons_self)
  constructor <;> simp only [more]
  · exact fun x h => .inl (s.entries x h)
  · exact fun x h => h.elim (s.path x) (.step active edge ·)
  · intro x hit
    rcases (mark x).mp hit with rfl | old
    · exact ⟨cs,edge,fun _ h => .inr h⟩
    · obtain ⟨ys,visit,cover⟩ := s.expanded x old
      exact ⟨ys,visit,fun y h => .inl (cover y h)⟩

theorem done (s : Frontier roots next marked []) :
    (∀ x, marked x ↔ Reach roots next x) ∧
    (∀ x, marked x → ∃ cs, next x = .ok cs ∧ ∀ y ∈ cs, marked y) := by
  obtain ⟨seeds,path,covered⟩ := s
  simp only [List.not_mem_nil,or_false] at seeds path covered
  refine ⟨fun x => ⟨path x, ?_⟩, covered⟩
  intro p
  induction p with
  | root h => exact seeds _ h
  | step _ edge child ih =>
    obtain ⟨ys,visit,cover⟩ := covered _ ih
    cases Except.ok.inj (edge.symm.trans visit)
    exact cover _ child

end Frontier
end Vive.Analysis.Reachable
