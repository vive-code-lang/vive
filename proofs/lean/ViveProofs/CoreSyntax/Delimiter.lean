-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! A clause ends immediately before the first token that fails its
    predicate, or at the end of the token list. -/
namespace ViveProofs.CoreSyntax

private theorem span_loop (p : α → Bool) (xs acc : List α) :
    List.span.loop p xs acc = (acc.reverse ++ xs.takeWhile p, xs.dropWhile p) := by
  induction xs generalizing acc with
  | nil => simp [List.span.loop]
  | cons x xs ih =>
    rw [List.span.loop.eq_2]
    cases h : p x <;> simp [h, ih]

theorem span_eq (p : α → Bool) (xs : List α) : xs.span p = (xs.takeWhile p, xs.dropWhile p) :=
  span_loop p xs []

structure Cut (p : α → Bool) (words before after : List α) : Prop where
  source : words = before ++ after
  items : ∀ w ∈ before, p w = true
  stop : ∀ w rest, after = w :: rest → p w = false

private theorem takeWhile_all (p : α → Bool) (xs : List α) : ∀ x ∈ xs.takeWhile p, p x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases eq : p x <;> simp [eq]
    exact ih

theorem Cut.read (h : Cut p words before after) : words.span p = (before,after) := by
  rw [span_eq,h.source,List.takeWhile_append_of_pos h.items,List.dropWhile_append_of_pos h.items]
  cases after with
  | nil => simp
  | cons w tail => simp [h.stop w tail rfl]

theorem cut_iff : List.span p words = (before,after) ↔ Cut p words before after := by
  refine ⟨?_,Cut.read⟩
  rw [span_eq,Prod.mk.injEq]
  rintro ⟨rfl,rfl⟩
  refine ⟨List.takeWhile_append_dropWhile.symm,takeWhile_all p words,?_⟩
  intro w rest eq
  simpa [eq] using List.head?_dropWhile_not p words

abbrev operandWord (word : String) := word != "?" && word != "else" && word != "->"

end ViveProofs.CoreSyntax
