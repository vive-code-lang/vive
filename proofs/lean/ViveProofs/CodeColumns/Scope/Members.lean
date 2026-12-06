-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns

namespace ViveProofs.CodeColumns.Members
open Vive.Source (Line)
open Vive.Surface.Frame.CodeColumns

private theorem delimiter (names cells : List String) (bare : ")" ∉ names) :
    (names ++ ")" :: cells).findIdx (· == ")") = names.length := by
  induction names with
  | nil => simp [List.findIdx_cons]
  | cons h t ih =>
    have head : h ≠ ")" := by intro eq; exact bare (by simp [eq])
    have tail : ")" ∉ t := fun mem => bare (List.mem_cons_of_mem _ mem)
    have test : (h == ")") = false := by simp [head]
    simp [List.findIdx_cons,test,ih tail]

/-- A group supplies exactly one ordinary row per name, in authored order. -/
theorem ordered (line : Line) (names cells : List String) (someName : names ≠ []) (bare : ")" ∉ names)
    (syntax_ : line.words = "(" :: (names ++ ")" :: cells)) :
    groupedRow line = names.map (fun name => {line with content := .text (name :: cells)}) := by
  simp [groupedRow,syntax_,delimiter names cells bare,someName,List.drop_append]

/-- A grouped name retains its entire source location. Both its name
    and its cells are tokens from the authored row. -/
structure Origin (parent child : Line) : Prop where
  number : child.number = parent.number
  file : child.file = parent.file
  column : child.column = parent.column
  filled : parent.words ≠ [] → child.words ≠ []
  tokens : ∀ word ∈ child.words, word ∈ parent.words

private theorem Origin.same (row : Line) : Origin row row := ⟨rfl,rfl,rfl,id,fun _ h => h⟩

private theorem origin (hit : child ∈ groupedRow parent) : Origin parent child := by
  unfold groupedRow at hit
  split at hit
  next rest words =>
    dsimp only at hit
    split at hit
    · cases List.mem_singleton.mp hit
      exact Origin.same _
    · obtain ⟨name,mem,rfl⟩ := List.mem_map.mp hit
      refine ⟨rfl,rfl,rfl,fun _ => List.cons_ne_nil _ _,?_⟩
      intro word found
      rw [words]
      apply List.mem_cons_of_mem
      cases List.mem_cons.mp found with
      | inl same => exact same ▸ List.mem_of_mem_take mem
      | inr cell => exact List.mem_of_mem_drop cell
  next =>
    cases List.mem_singleton.mp hit
    exact Origin.same _

theorem expanded (hit : child ∈ (expandMembers rows).toList) :
    ∃ parent ∈ rows.toList, Origin parent child := by
  unfold expandMembers at hit
  split at hit <;> try exact ⟨child,hit,Origin.same child⟩
  split at hit <;> try exact ⟨child,hit,Origin.same child⟩
  obtain ⟨parent,source,member⟩ := List.mem_flatMap.mp hit
  exact ⟨parent,source,origin member⟩

end ViveProofs.CodeColumns.Members
