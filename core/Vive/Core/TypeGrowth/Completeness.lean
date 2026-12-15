-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Forest.Strong
import Vive.Core.TypeGrowth.Rank

/-! A growing edge is rejected exactly when its target can reach its
    source in the original parameter graph. -/
namespace Vive.Core.TypeGrowth
open Vive.ControlFlow.Forest (level)

private theorem components_run (es : List Edge) :
    Vive.ControlFlow.components? (graph (index es) es) = some (groups es) := by
  obtain ⟨gs,done⟩ := Option.isSome_iff_exists.mp (Vive.ControlFlow.components_iff.mpr (valid es))
  rw [groups,done]; rfl

private theorem forward (path : Path es x y n) :
    level (groups es) (index es)[y]! ≤ level (groups es) (index es)[x]! := by
  induction path with
  | empty => exact Nat.le_refl _
  | edge mem _ ih =>
    have bound := index_bound (present mem).1
    exact Nat.le_trans ih ((rows es).before (by simpa using bound) ((arc_iff bound).mpr ⟨_,mem,rfl,rfl⟩))

/-- Each indexed component contains precisely vertices that can reach one
    another through parameter edges. The numbering preserves vertex identity. -/
theorem connected (src : x ∈ index es) (dst : y ∈ index es)
    (same : level (groups es) (index es)[x]! = level (groups es) (index es)[y]!) :
    ∃ n, Path es x y n := by
  apply Classical.byContradiction
  intro no
  let missing := fun i => ∃ v ∈ index es, (index es)[v]! = i ∧ ¬∃ n, Path es v y n
  have closed : ∀ u, missing u → ∀ w ∈ (graph (index es) es)[u]!, missing w := by
    rintro _ ⟨v,hit,rfl,absent⟩ w edge
    obtain ⟨e,mem,rfl,atSrc⟩ := (arc_iff (index_bound hit)).mp edge
    obtain ⟨a,b⟩ := present mem
    have eq := index_unique hit a atSrc
    exact ⟨e.dst,b,rfl,fun ⟨_,path⟩ => absent ⟨_,eq ▸ Path.edge mem path⟩⟩
  obtain ⟨v,hit,id,denied⟩ := Vive.ControlFlow.Forest.component_closed (components_run es)
    closed (by simpa using index_bound src) same ⟨x,src,rfl,no⟩
  rw [index_unique hit dst id] at denied
  exact denied ⟨_,.empty⟩

/-- The first diagnostic is selected from exactly the growing edges
    that close a cycle, in the input order. -/
theorem bad_iff (mem : e ∈ es) :
    bad (index es) (colors es) e ↔ e.grows ∧ ∃ n, Path es e.dst e.src n := by
  obtain ⟨a,b⟩ := present mem
  simp only [bad,Bool.and_eq_true,beq_iff_eq,color_eq _ (index_bound a),color_eq _ (index_bound b)]
  constructor
  · exact fun ⟨grow,eq⟩ => ⟨grow,connected b a eq.symm⟩
  · exact fun ⟨grow,_,path⟩ => ⟨grow,Nat.le_antisymm (forward path) (forward (.edge mem .empty))⟩

end Vive.Core.TypeGrowth
