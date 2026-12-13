-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Loops
import Vive.Editor.Physical

/-! Frame indexing retains the original document, checked uses and editable body ranges. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

structure Anchors where
  doc : Document
  error : Option String
  uses : Std.HashMap Lean.Lsp.Position Symbol
  bodies : Std.HashMap String Lean.Lsp.Range

def anchors (i : Index) : Anchors := ⟨i.doc,i.error,i.uses,i.bodies⟩

/-- Frame headers and slots leave both checked uses and receiver sites in place. -/
def entries (i : Index) := (anchors i,i.methodSites)

theorem retaining_anchors {f : α → Index → Id (ForInStep Index)} {xs : List α}
    (stay : ∀ a s, anchors (f a s).run.value = anchors s)
    (root : anchors start = a) : anchors (forIn xs start f) = a :=
  (fixed anchors stay xs start).trans root

@[simp] theorem headers_entries (idx : Index) : entries (idx.headers docs names visibleCalls) = entries idx := by
  unfold Index.headers; index_loops
  apply fixed entries
  intro f i; simp only [Id.run]; split <;> rfl

@[simp] theorem headers_anchors (idx : Index) : anchors (idx.headers docs names visibleCalls) = anchors idx :=
  congrArg Prod.fst (headers_entries idx)

private def marks (i : Index) := (entries i,i.globals)

private theorem indexed (idx : Index) : marks (idx.frameSlots p bounds lookup) = marks idx := by
  unfold Index.frameSlots; index_loops
  apply retaining marks
  · rintro ⟨name,pc⟩ i
    simp only [Id.run]
    split <;> rfl
  · apply retaining marks
    · intro n i; simp only [Id.run]; split <;> rfl
    · apply fixed marks
      intro s i; simp only [Id.run]; split <;> rfl

@[simp] theorem slots_entries (idx : Index) : entries (idx.frameSlots p bounds lookup) = entries idx := congrArg Prod.fst (indexed idx)

@[simp] theorem slots_anchors (idx : Index) : anchors (idx.frameSlots p bounds lookup) = anchors idx :=
  congrArg Prod.fst (slots_entries idx)

@[simp] theorem slots_globals (idx : Index) : (idx.frameSlots p bounds lookup).globals = idx.globals := congrArg Prod.snd (indexed idx)

theorem keptFirst {f : α → MProd Index β → Id (ForInStep (MProd Index β))} {xs : List α}
    (stay : ∀ a s, (f a s).run.value.1.doc = s.1.doc) :
    (forIn xs start f).run.1.doc = start.1.doc :=
  fixed (fun s => s.1.doc) stay xs start

@[simp] theorem frames_entries (idx : Index) : entries (idx.frames procs prefixes) = entries idx := by
  unfold Index.frames; index_loops
  apply fixed (fun x : MProd _ Index => entries x.2)
  rintro ⟨p,s⟩ ⟨bounds,i⟩
  simp only [Id.run]
  split <;> first | rfl | exact slots_entries ..

@[simp] theorem frames_anchors (idx : Index) : anchors (idx.frames procs prefixes) = anchors idx :=
  congrArg Prod.fst (frames_entries idx)

@[simp] theorem types_entries (idx : Index) : entries (idx.frameTypes docs units rs origin) = entries idx := by
  unfold Index.frameTypes; index_loops
  apply fixed entries
  intro unit i
  apply fixed entries
  intro d j
  cases h : Vive.Source.recordModifiers d.header.words with
  | mk one rest =>
    obtain ⟨two,words⟩ := rest
    simp only [Id.run,h]
    repeat' first | rfl | split

@[simp] theorem types_anchors (idx : Index) : anchors (idx.frameTypes docs units rs origin) = anchors idx :=
  congrArg Prod.fst (types_entries idx)

@[simp] theorem methods_anchors (idx : Index) : anchors (idx.methodUses units origin) = anchors idx := rfl

@[simp] theorem methods (idx : Index) : (idx.methodUses units origin).doc = idx.doc := rfl

@[simp] theorem headers (idx : Index) : (idx.headers docs names visibleCalls).doc = idx.doc :=
  congrArg Anchors.doc (headers_anchors idx)

@[simp] theorem slots (idx : Index) : (idx.frameSlots p bounds lookup).doc = idx.doc :=
  congrArg Anchors.doc (slots_anchors idx)

@[simp] theorem frames (idx : Index) : (idx.frames procs prefixes).doc = idx.doc :=
  congrArg Anchors.doc (frames_anchors idx)

@[simp] theorem types (idx : Index) : (idx.frameTypes docs units rs origin).doc = idx.doc :=
  congrArg Anchors.doc (types_anchors idx)


end State

end ViveProofs.Diagnostics.Editor
