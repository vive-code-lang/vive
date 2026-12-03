-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Scalar
import ViveProofs.Diagnostics.Editor.State.Frames
import Vive.Editor.Project

/-! The package image indexes the document passed for validation. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

@[simp] theorem qualified (idx : Index) : (Project.qualified idx ctx syms).doc = idx.doc := by
  unfold Project.qualified; index_loops
  apply kept
  rintro ⟨alias,key⟩ i
  simp only [Id.run]
  cases ctx.scope.module? key
  · rfl
  · apply kept
    intro n j
    simp only [Id.run]
    repeat' first | rfl | split

private theorem step (i : Index) : (ForInStep.yield i).value = i := rfl

theorem image (doc : Document) : (Project.index doc spec img deps a).doc = doc := by
  unfold Project.index; index_loops
  generalize h : (forIn (deps ++ [img]) (MProd.mk _ _) _ : Id (MProd Index Symbols)) = pair
  have own : pair.1.doc = doc := by
    rw [←h]
    apply keptFirst
    intro dep r
    apply kept
    intro m i
    simp only [Id.run]
    repeat' first | rfl | split
  obtain ⟨idx,syms⟩ := pair
  clear h
  change idx.doc = doc at own
  dsimp only
  all_goals
    repeat' first
      | simp only [locals,frames,types,added,noted,Id.run,State.qualified,step]
      | assumption
      | split
      | apply retained <;> intros
      | rfl


private abbrev Choice := MProd (Option (Option Index)) Unit

private def Good (doc : Document) (pair : Choice) := ∀ i, pair.fst = some (some i) → i.doc = doc

private theorem choice {f : α → Choice → Id (ForInStep Choice)} {xs : List α}
    (stay : ∀ a s, Good doc (f a s).run.value) (seed : Good doc start) :
    Good doc (forIn xs start f).run := by
  induction xs generalizing start with
  | nil => exact seed
  | cons a xs ih =>
    have eq := stay a start
    rw [List.forIn_cons]
    cases r : f a start with
    | done s => rw [r] at eq; exact eq
    | yield s => rw [r] at eq; exact ih eq

theorem projected {p : Project} (hit : p.index? doc = some i) : i.doc = doc := by
  unfold Project.index? at hit
  simp only [Id.run,bind,pure,Id.instMonad] at hit
  generalize output : (forIn p.packages _ _ : Id Choice) = pair at hit
  have good : Good doc pair := by
    rw [←output,←Array.forIn_toList]
    apply choice
    · intro spec current
      simp only [Id.run]
      repeat' first
        | solve | simp [Good,ForInStep.value,image]
        | split
    · simp [Good]
  cases h : pair.fst <;> simp [h] at hit
  exact good i (h.trans (congrArg some hit))


end State

end ViveProofs.Diagnostics.Editor
