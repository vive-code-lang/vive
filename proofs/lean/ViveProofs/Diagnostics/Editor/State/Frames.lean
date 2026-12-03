-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Loops
import Vive.Editor.Physical

/-! Frame places, headers, types and bounds inhabit the original editor document. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

@[simp] theorem headers (idx : Index) : (idx.headers docs sigs).doc = idx.doc := by
  unfold Index.headers; index_loops
  apply kept
  intro f i; simp only [Id.run]; split <;> rfl

@[simp] theorem slots (idx : Index) : (idx.frameSlots p bounds).doc = idx.doc := by
  unfold Index.frameSlots; index_loops
  apply retained
  · rintro ⟨name,pc⟩ i
    simp only [Id.run]
    split <;> rfl
  · apply retained
    · intro n i; simp only [Id.run]; split <;> rfl
    · apply kept
      intro s i; simp only [Id.run]; split <;> rfl

theorem keptFirst {f : α → MProd Index β → Id (ForInStep (MProd Index β))} {xs : List α}
    (stay : ∀ a s, (f a s).run.value.1.doc = s.1.doc) :
    (forIn xs start f).run.1.doc = start.1.doc :=
  fixed (fun s => s.1.doc) stay xs start

@[simp] theorem frames (idx : Index) : (idx.frames procs).doc = idx.doc := by
  unfold Index.frames; index_loops
  apply keptFirst
  rintro ⟨p,s⟩ ⟨i,stop⟩
  simp only [Id.run]
  split <;> first | rfl | exact slots ..

@[simp] theorem types (idx : Index) : (idx.frameTypes docs units rs origin).doc = idx.doc := by
  unfold Index.frameTypes; index_loops
  apply kept
  intro unit i
  apply kept
  intro d j
  cases h : Vive.Source.recordModifiers d.header.words with
  | mk one rest =>
    obtain ⟨two,words⟩ := rest
    simp only [Id.run,h]
    repeat' first | rfl | split


end State

end ViveProofs.Diagnostics.Editor
