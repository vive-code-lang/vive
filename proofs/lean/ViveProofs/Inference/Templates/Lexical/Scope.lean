-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Lexical.References
import ViveProofs.Inference.Traversal

/-! Pattern variables are introduced in order, skipping wildcard
    positions. A declaration may shadow an outer local and receives
    its own identity in the current scope. -/

namespace ViveProofs.Inference.Templates.Lexical

open Vive.Surface Vive.Surface.Elaboration

open Elaboration.Templates (Locals Definitions)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

abbrev Vars := Std.HashSet String

def Binds (s : Locals) (t : Token) (u : Locals) :=
  t.text ∉ s.bound ∧ u = {s with visible := s.visible.insert t.text, bound := s.bound.insert t.text,
                                  indices := s.indices.erase t.text}

theorem introduces (path : String) (s : Locals) (name : Token) (u : Locals) :
    Elaboration.Templates.introduce path s name = .ok u ↔ Binds s name u := by
  unfold Elaboration.Templates.introduce Binds
  by_cases clash : name.text ∈ s.bound <;>
    simp [← Std.HashSet.mem_iff_contains,clash,failAt,Bind.bind,Except.bind,pure,Except.pure]
  exact eq_comm

def PatternName (s : Locals) (t : Token) (u : Locals) :=
  (t.text = "_" ∧ u = s) ∨ (t.text ≠ "_" ∧ Binds s t u)

def Chain (step : σ → α → σ → Prop) : σ → List α → σ → Prop
  | s, [], z => s = z
  | s, a::as, z => ∃ u, step s a u ∧ Chain step u as z

theorem chain (step : σ → α → σ → Prop) : Series step (Chain step) := ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

def Pattern (visible : Vars) (names : Array Token) (inner : Vars) :=
  ∃ u, Chain PatternName {visible} names.toList u ∧ u.visible = inner

theorem pattern_iff (path : String) (visible : Vars) (names : Array Token) (inner : Vars) :
    Elaboration.Templates.pattern path visible names = .ok inner ↔ Pattern visible names inner := by
  let action := fun (s : Locals) (t : Token) => if t.text == "_" then pure s else Elaboration.Templates.introduce path s t
  have one (s t u) : action s t = .ok u ↔ PatternName s t u := by
    by_cases wild : t.text = "_" <;> simp [PatternName,action,wild,introduces,pure,Except.pure]
    exact eq_comm
  have all := (chain PatternName).array (xs := names) (f := action) (fun s x _ u => one s x u)
  unfold Elaboration.Templates.pattern
  simp only [bind_ok,pure_ok]
  change (∃ u, names.foldlM action {visible} = .ok u ∧ u.visible = inner) ↔ _
  simp only [all,Pattern]

theorem unit_bind {p : Except String Unit} {k : Unit → Except String α} :
    (p >>= k) = .ok x ↔ p = .ok () ∧ k () = .ok x := by
  rw [bind_ok]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(),h⟩⟩

def visit (xs : Array α) (check : α → Except String Unit) : Except String Unit := do
  for x in xs do check x

theorem visit_iff (xs : Array α) (check : α → Except String Unit) :
    visit xs check = .ok () ↔ ∀ x ∈ xs, check x = .ok () := by
  have each (items : List α) : Traversal.sequence check items = .ok () ↔ ∀ x ∈ items, check x = .ok () := by
    induction items with
    | nil => simp [Traversal.sequence,pure_ok]
    | cons x xs ih => simp only [Traversal.sequence,unit_bind,ih,List.forall_mem_cons]
  unfold visit
  rw [Traversal.forIn_sequence,each]
  simp

theorem visit_rule {good : α → Prop} {act : α → Except String Unit} {xs : Array α}
    (h : ∀ x ∈ xs, act x = .ok () ↔ good x) : visit xs act = .ok () ↔ ∀ x ∈ xs, good x := by
  rw [visit_iff]
  exact ⟨fun all x mem => (h _ mem).mp (all x mem), fun all x mem => (h _ mem).mpr (all x mem)⟩

end ViveProofs.Inference.Templates.Lexical
