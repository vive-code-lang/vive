-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Surface

/-! Position identity and the originating entry of an editor index lookup. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

abbrev Pos := Lean.Lsp.Position

private theorem eq_test (a b : Pos) : (a == b) = (a.line == b.line && a.character == b.character) := rfl

scoped instance : LawfulBEq Pos where
  eq_of_beq {a b} h := by
    cases a; cases b
    simpa [eq_test] using h
  rfl {a} := by simp [eq_test]

theorem origin {xs : List α} {f : α → σ → Id (ForInStep σ)} (P : σ → Prop) (hit : P (forIn xs start f).run)
    (one : ∀ x ∈ xs, ∀ s, P (f x s).run.value → P s ∨ Q) : P start ∨ Q := by
  induction xs generalizing start with
  | nil => exact .inl hit
  | cons x xs ih =>
    rw [List.forIn_cons] at hit
    have h := one x List.mem_cons_self start
    cases eq : f x start <;> rw [eq] at h hit
    · exact h hit
    · rcases ih hit (fun item mem => one item (List.mem_cons_of_mem _ mem)) with prior | came
      · exact h prior
      · exact .inr came

theorem inserted {uses : Std.HashMap Pos Symbol} {p k : Pos} (h : (uses.insert p sym)[k]? = some selected_) :
    uses[k]? = some selected_ ∨ (p = k ∧ sym = selected_) := by
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i eq
    exact .inr ⟨beq_iff_eq.mp eq,Option.some.inj h⟩
  · exact .inl h


end Navigation

end ViveProofs.Diagnostics.Editor
