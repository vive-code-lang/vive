-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Scalar
import ViveProofs.Diagnostics.Editor.State.Frames
import ViveProofs.Diagnostics.Editor.State.Assignment

/-! The package image indexes the document passed for validation. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

private theorem rebound (idx : Index) (bs : Array Binding) : entries {idx with locals := bs} = entries idx := rfl

@[simp] theorem qualified_entries (idx : Index) : entries (Project.qualified idx ctx syms) = entries idx := by
  unfold Project.qualified; index_loops
  rw [rebound]
  apply fixed entries
  rintro ⟨alias,key⟩ i
  simp only [Id.run]
  cases ctx.scope.module? key
  · rfl
  · apply fixed entries
    intro n j
    simp only [Id.run]
    repeat' first | rfl | split

@[simp] theorem qualified_anchors (idx : Index) : anchors (Project.qualified idx ctx syms) = anchors idx :=
  congrArg Prod.fst (qualified_entries idx)

@[simp] theorem qualified (idx : Index) : (Project.qualified idx ctx syms).doc = idx.doc :=
  congrArg Anchors.doc (qualified_anchors idx)

@[simp] theorem private_anchors (idx : Index) : anchors (Project.privateHeaders idx img) = anchors idx := rfl

private theorem step (i : Index) : (ForInStep.yield i).value = i := rfl

/-- The file starts without variable or receiver entries. Lowering resolves
    its receiver calls after private headers and before the local frame slots. -/
theorem frame_setup (doc : Document) :
    ∃ prior ps, entries prior = entries {doc} ∧
      Project.frameIndex doc spec img deps a disk =
        ((Project.privateHeaders prior img).methodUses a.modules (spec.request.identity ++ "/" ++ disk)).frames ps := by
  unfold Project.frameIndex; index_loops
  generalize h : (forIn (deps ++ [img]) (MProd.mk _ _) _ : Id (MProd Index SymbolCatalog)) = pair
  have own : entries pair.1 = entries {doc} := by
    rw [←h]
    apply fixed (fun x : MProd Index SymbolCatalog => entries x.1)
    intro dep r
    apply fixed entries
    intro m i
    simp only [Id.run]
    repeat' first | rfl | split
  obtain ⟨idx,syms⟩ := pair
  clear h
  change entries idx = entries {doc} at own
  dsimp only
  split <;> refine ⟨_,_,?_,rfl⟩
  all_goals repeat' first
    | simp only [types_entries,Id.run,qualified_entries,step]
    | assumption
    | split
    | apply retaining entries <;> intros
    | rfl

theorem frame_index (doc : Document) : anchors (Project.frameIndex doc spec img deps a disk) = anchors {doc} := by
  obtain ⟨prior,ps,start,done_⟩ := frame_setup (spec := spec) (img := img) (deps := deps) (a := a) (disk := disk) doc
  rw [done_,frames_anchors,methods_anchors,private_anchors]
  exact congrArg Prod.fst start

theorem indexed_doc (doc : Document) : (Project.frameIndex doc spec img deps a disk).doc = doc :=
  congrArg Anchors.doc (frame_index doc)

private theorem note (i : Index) : inspection (i.noteBody raw) = inspection i := by
  unfold Index.noteBody; repeat' first | rfl | split

private theorem with_global (i : Index) : inspection (i.add key sym) = inspection i := rfl

private theorem base (doc : Document) : review (Project.frameIndex doc spec img deps a disk) = (doc,none) :=
  congrArg (fun h : Anchors => (h.doc,h.error)) (frame_index doc)

theorem image_inspection (doc : Document) :
    inspection (Project.index doc spec img deps a) =
      inspection (Project.frameIndex doc spec img deps a (doc.path.drop (spec.request.directory.length+1))) := by
  unfold Project.index; index_loops
  repeat' first
    | simp only [locals_inspection,with_global,note,Id.run,step]
    | split
    | apply fixed inspection; intros
    | rfl

theorem image_review (doc : Document) : review (Project.index doc spec img deps a) = (doc,none) :=
  (congrArg Prod.fst (image_inspection doc)).trans (base doc)

theorem image (doc : Document) : (Project.index doc spec img deps a).doc = doc :=
  congrArg Prod.fst (image_review doc)

theorem projected {p : Project} (hit : p.index? doc = some i) : i.doc = doc := by
  cases assigned hit with
  | error => rfl
  | source => exact image doc


end State

end ViveProofs.Diagnostics.Editor
