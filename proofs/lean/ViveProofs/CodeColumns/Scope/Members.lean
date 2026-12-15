-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Lists
import Vive.Surface.Frame.CodeColumns.Source
import ViveProofs.CoreSyntax.Delimiter

namespace ViveProofs.CodeColumns.Members
open Vive.Source (Line)
open Vive.Surface.Frame.CodeColumns

/-- A group supplies exactly one ordinary row per name, in authored order. -/
theorem ordered (line : Line) (names cells : List String) (someName : names ≠ []) (bare : ")" ∉ names)
    (syntax_ : line.words = "(" :: (names ++ ")" :: cells)) :
    groupedRow line = names.map (fun name => {line with content := .text (name :: cells)}) := by
  have cut : CoreSyntax.Cut (· != ")") (names ++ ")" :: cells) names (")" :: cells) := by
    refine ⟨rfl,?_,by simp⟩
    intro name mem
    simp only [bne_iff_ne]
    exact fun same => bare (same ▸ mem)
  simp [groupedRow,syntax_,cut.read,someName]

/-- A grouped name retains its entire source location. Both its name
    and its cells are tokens from the authored row. -/
structure Origin (parent child : Line) : Prop where
  number : child.number = parent.number
  file : child.file = parent.file
  column : child.column = parent.column
  filled : parent.words ≠ [] → child.words ≠ []
  tokens : ∀ word ∈ child.words, word ∈ parent.words

private theorem Origin.same (row : Line) : Origin row row := ⟨rfl,rfl,rfl,id,fun _ h => h⟩

theorem origin (hit : child ∈ groupedRow parent) : Origin parent child := by
  unfold groupedRow at hit
  split at hit
  next rest words =>
    simp only [CoreSyntax.span_eq] at hit
    split at hit
    · cases List.mem_singleton.mp hit
      exact Origin.same _
    · obtain ⟨name,mem,rfl⟩ := List.mem_map.mp hit
      refine ⟨rfl,rfl,rfl,fun _ => List.cons_ne_nil _ _,?_⟩
      intro word found
      rw [words]
      apply List.mem_cons_of_mem
      cases List.mem_cons.mp found with
      | inl same => exact same ▸ (List.takeWhile_prefix _).subset mem
      | inr cell => exact (List.dropWhile_suffix _).subset (List.mem_of_mem_tail cell)
  next =>
    cases List.mem_singleton.mp hit
    exact Origin.same _

theorem expanded (hit : child ∈ (expandMembers rows).toList) :
    ∃ parent ∈ rows.toList, Origin parent child := by
  unfold expandMembers at hit
  split at hit <;> try exact ⟨child,hit,Origin.same child⟩
  split at hit <;> try exact ⟨child,hit,Origin.same child⟩
  rw [Lists.append_groups] at hit
  obtain ⟨parent,source,member⟩ := List.mem_flatMap.mp hit
  exact ⟨parent,source,origin member⟩

end ViveProofs.CodeColumns.Members
