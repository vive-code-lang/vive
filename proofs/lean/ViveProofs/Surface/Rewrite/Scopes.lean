-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Rewrite.Decision
import ViveProofs.Effects.Generation.Statements

/-! Lexical renaming preserves the occurrence of a task scope in
    a procedural body. Its nested blocks stay in the same positions,
    including the failure body of a pattern binding. -/

namespace ViveProofs.Surface.Rewrite

open Vive.Surface

open ViveProofs.Effects.Generation (ScopeIn InBlock subblocks)

private theorem single (h : r x y) : Paired r #[x] #[y] := by
  refine ⟨rfl, ?_⟩
  intro i a b
  have : i = 0 := by simpa using a
  subst i
  exact h

private theorem double (h : r x y) (k : r a b) : Paired r #[x, a] #[y, b] := by
  refine ⟨rfl, ?_⟩
  intro i l u
  have bound : i < 2 := l
  have : i = 0 ∨ i = 1 := by omega
  cases this with
  | inl zero => subst i; exact h
  | inr one => subst i; exact k

theorem CaseArm.body (h : CaseArm p a b) : Block p a.2.2 b.2.2 := by
  cases h
  exact ⟨by assumption, by assumption⟩

theorem Statement.nested (h : Statement p x y) : Paired (Block p) (subblocks x) (subblocks y) := by
  cases h <;> simp only [subblocks]
  case branch _ left pos right neg => exact double ⟨left, pos⟩ ⟨right, neg⟩
  case matchValue _ size arms =>
    refine ⟨by simpa using size, ?_⟩
    intro i a b
    simp only [Array.getElem_map]
    exact CaseArm.body (arms i (by simpa using a) (by simpa using b))
  all_goals first
    | exact single ⟨by assumption, by assumption⟩
    | exact ⟨rfl, by simp [Each]⟩

private theorem forward (work : ScopeIn x) (h : Statement p x y) : ScopeIn y := by
  induction work generalizing y with
  | scope => cases h; exact .scope
  | inside sub member _ ih =>
    obtain ⟨_, loc, block⟩ := h.nested.mem_left sub
    obtain ⟨_, m, rel⟩ := Paired.mem_left block member
    exact .inside loc m (ih rel)

private theorem backward (work : ScopeIn y) (h : Statement p x y) : ScopeIn x := by
  induction work generalizing x with
  | scope => cases h; exact .scope
  | inside sub member _ ih =>
    obtain ⟨_, loc, block⟩ := h.nested.mem_right sub
    obtain ⟨_, m, rel⟩ := Paired.mem_right block member
    exact .inside loc m (ih rel)

theorem Statement.scope (h : Statement p x y) : ScopeIn x ↔ ScopeIn y :=
  ⟨fun work => forward work h, fun work => backward work h⟩

theorem Block.scope (h : Block p xs ys) : InBlock xs ↔ InBlock ys :=
  Paired.exists_iff ⟨h.1, fun i a b => (h.2 i a b).scope⟩

theorem block_scope {r : NameRewrite} {xs ys : Array Stmt} (ok : xs.mapM r.stmt = .ok ys) : InBlock xs ↔ InBlock ys := (block ok).scope

end ViveProofs.Surface.Rewrite
