-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Scalar
import ViveProofs.Diagnostics.Editor.State.Frames
import ViveProofs.Diagnostics.Editor.State.Assignment

/-! The package image indexes the document passed for validation. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

private theorem rebound (idx : Index) (bs : Array Binding) : anchors {idx with locals := bs} = anchors idx := rfl

@[simp] theorem qualified_anchors (idx : Index) : anchors (Project.qualified idx ctx syms) = anchors idx := by
  unfold Project.qualified; index_loops
  rw [rebound]
  apply fixed anchors
  rintro ⟨alias,key⟩ i
  simp only [Id.run]
  cases ctx.scope.module? key
  · rfl
  · apply fixed anchors
    intro n j
    simp only [Id.run]
    repeat' first | rfl | split

@[simp] theorem qualified (idx : Index) : (Project.qualified idx ctx syms).doc = idx.doc :=
  congrArg Anchors.doc (qualified_anchors idx)

@[simp] theorem private_anchors (idx : Index) : anchors (Project.privateHeaders idx img) = anchors idx := rfl

private theorem step (i : Index) : (ForInStep.yield i).value = i := rfl

theorem frame_index (doc : Document) : anchors (Project.frameIndex doc spec img deps a disk) = anchors {doc} := by
  unfold Project.frameIndex; index_loops
  generalize h : (forIn (deps ++ [img]) (MProd.mk _ _) _ : Id (MProd Index SymbolCatalog)) = pair
  have own : anchors pair.1 = anchors {doc} := by
    rw [←h]
    apply fixed (fun x : MProd Index SymbolCatalog => anchors x.1)
    intro dep r
    apply fixed anchors
    intro m i
    simp only [Id.run]
    repeat' first | rfl | split
  obtain ⟨idx,syms⟩ := pair
  clear h
  change anchors idx = anchors {doc} at own
  dsimp only
  repeat' first
    | simp only [private_anchors,frames_anchors,methods_anchors,types_anchors,Id.run,qualified_anchors,step]
    | assumption
    | split
    | apply retaining_anchors <;> intros
    | rfl

theorem indexed_doc (doc : Document) : (Project.frameIndex doc spec img deps a disk).doc = doc :=
  congrArg Anchors.doc (frame_index doc)

private theorem note (i : Index) : review (i.noteBody raw) = review i := by
  unfold Index.noteBody; repeat' first | rfl | split

private theorem with_global (i : Index) : review (i.add key sym) = review i := rfl

private theorem base (doc : Document) : review (Project.frameIndex doc spec img deps a disk) = (doc,none) :=
  congrArg (fun h : Anchors => (h.doc,h.error)) (frame_index doc)

theorem image_review (doc : Document) : review (Project.index doc spec img deps a) = (doc,none) := by
  unfold Project.index; index_loops
  repeat' first
    | simp only [locals_review,with_global,note,Id.run,base,step]
    | split
    | refine (fixed review ?_ _ _).trans (base doc); intros
    | rfl

theorem image (doc : Document) : (Project.index doc spec img deps a).doc = doc :=
  congrArg Prod.fst (image_review doc)

theorem projected {p : Project} (hit : p.index? doc = some i) : i.doc = doc := by
  cases assigned hit with
  | error => rfl
  | source => exact image doc


end State

end ViveProofs.Diagnostics.Editor
