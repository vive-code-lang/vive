-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build

namespace Vive.Core.SSA.Graph

/-- A retained graph or a fresh allocation after a local rewrite. -/
def From (current original : Graph) :=
  current = original ∨ ∃ d code calls kept, current = build d code calls kept

theorem From.self : From g g := .inl rfl
theorem From.built (d code calls kept) : From (build d code calls kept) g := .inr ⟨d,code,calls,kept,rfl⟩

theorem From.trans (h : From b a) (k : From c b) : From c a := by
  rcases k with rfl | fresh
  · exact h
  · exact .inr fresh

theorem From.keeps (source : From g original) (h : original.Generated) : g.Generated := by
  rcases source with rfl|⟨_,_,_,_,rfl⟩
  · exact h
  · exact generated _ _ _ _

end Vive.Core.SSA.Graph
