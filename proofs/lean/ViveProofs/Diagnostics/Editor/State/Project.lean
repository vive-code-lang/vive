-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Frames
import ViveProofs.Diagnostics.Editor.State.Assignment

/-! The package image indexes the active document and resolves receiver sites in its file scope. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

private theorem rebound (idx : Index) (bs : Array Binding) : entries {idx with locals := bs} = entries idx := rfl

theorem file_entries (doc : Document) :
    entries (Project.fileIndex doc spec img scope calls modules names) = entries {doc} := by
  unfold Project.fileIndex; index_loops
  cases scope
  · rfl
  · simp only [rebound]
    apply retaining entries
    · rintro ⟨name,key⟩ i
      simp only [Id.run]; split <;> rfl
    · apply retaining entries
      · rintro ⟨name,key⟩ i; rfl
      · apply retaining entries
        · rintro ⟨name,key⟩ i
          simp only [Id.run]; split <;> rfl
        · rfl

@[simp] theorem private_anchors (idx : Index) : anchors (Project.privateHeaders idx img) = anchors idx := rfl

private theorem step (i : Index) : (ForInStep.yield i).value = i := rfl

/-- Imports and dependency types leave the receiver sites empty. Only
    the lowered modules for this document key can supply those sites. -/
theorem frame_setup (doc : Document) :
    ∃ prior ps prefixes, entries prior = entries {doc} ∧
      Project.index doc spec img deps a =
        ((Project.privateHeaders prior img).methodUses a.modules (Project.documentKey spec.request doc.path)).frames ps prefixes := by
  unfold Project.index; index_loops
  refine ⟨_,_,_,?_,rfl⟩
  apply retaining entries
  · intro p i
    simp only [Id.run]
    repeat' first | rfl | split
  apply retaining entries
  · intro dep i
    simp only [Id.run]
    split <;> simp only [step,types_entries] <;> rfl
  exact file_entries doc

theorem frame_index (doc : Document) : anchors (Project.index doc spec img deps a) = anchors {doc} := by
  obtain ⟨prior,ps,prefixes,start,done_⟩ := frame_setup (spec := spec) (img := img) (deps := deps) (a := a) doc
  rw [done_,frames_anchors,methods_anchors,private_anchors]
  exact congrArg Prod.fst start

theorem image_review (doc : Document) :
    ((Project.index doc spec img deps a).doc, (Project.index doc spec img deps a).error) = (doc,none) :=
  congrArg (fun h : Anchors => (h.doc,h.error)) (frame_index doc)

theorem image (doc : Document) : (Project.index doc spec img deps a).doc = doc :=
  congrArg Anchors.doc (frame_index doc)

theorem projected {p : Project} (hit : p.index? doc = some i) : i.doc = doc := by
  cases assigned hit with
  | error => rfl
  | source => exact image doc

end State

end ViveProofs.Diagnostics.Editor
