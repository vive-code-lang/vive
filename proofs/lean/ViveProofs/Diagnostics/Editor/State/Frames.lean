-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Loops
import Vive.Editor.Physical

/-! Frame indexing retains the original document and editable body ranges. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

structure Anchors where
  doc : Document
  error : Option String
  bodies : Std.HashMap String Lean.Lsp.Range

def anchors (i : Index) : Anchors := ⟨i.doc,i.error,i.bodies⟩

/-- Frame headers and slots leave receiver sites in place. -/
def entries (i : Index) := (anchors i,i.lowered.get)

theorem retaining_anchors {f : α → Index → Id (ForInStep Index)} {xs : List α}
    (stay : ∀ a s, anchors (f a s).run.value = anchors s)
    (root : anchors start = a) : anchors (forIn xs start f) = a :=
  (fixed anchors stay xs start).trans root

@[simp] theorem headers_entries (idx : Index) : entries (idx.headers docs names visibleCalls) = entries idx := rfl

@[simp] theorem headers_anchors (idx : Index) : anchors (idx.headers docs names visibleCalls) = anchors idx := rfl

@[simp] theorem slots_entries (idx : Index) : entries (idx.frameSlots p bounds source headerIndex owner lifted).1 = entries idx := rfl

@[simp] theorem slots_anchors (idx : Index) : anchors (idx.frameSlots p bounds source headerIndex owner lifted).1 = anchors idx := rfl

@[simp] theorem slots_globals (idx : Index) : (idx.frameSlots p bounds source headerIndex owner lifted).1.globals = idx.globals := rfl

theorem keptFirst {f : α → MProd Index β → Id (ForInStep (MProd Index β))} {xs : List α}
    (stay : ∀ a s, (f a s).run.value.1.doc = s.1.doc) :
    (forIn xs start f).run.1.doc = start.1.doc :=
  fixed (fun s => s.1.doc) stay xs start

@[simp] theorem frames_entries (idx : Index) : entries (idx.frames procs prefixes) = entries idx := rfl

@[simp] theorem frames_anchors (idx : Index) : anchors (idx.frames procs prefixes) = anchors idx := rfl

@[simp] theorem types_entries (idx : Index) : entries (idx.frameTypes docs units rs origin keys expansion) = entries idx := rfl

@[simp] theorem types_anchors (idx : Index) : anchors (idx.frameTypes docs units rs origin keys expansion) = anchors idx := rfl

@[simp] theorem methods_anchors (idx : Index) : anchors (idx.bodyUses units origin namespaces visible) = anchors idx := rfl

@[simp] theorem methods (idx : Index) : (idx.bodyUses units origin namespaces visible).doc = idx.doc := rfl

@[simp] theorem headers (idx : Index) : (idx.headers docs names visibleCalls).doc = idx.doc := rfl

@[simp] theorem slots (idx : Index) : (idx.frameSlots p bounds source headerIndex owner lifted).1.doc = idx.doc := rfl

@[simp] theorem frames (idx : Index) : (idx.frames procs prefixes).doc = idx.doc := rfl

@[simp] theorem types (idx : Index) : (idx.frameTypes docs units rs origin keys expansion).doc = idx.doc := rfl


end State

end ViveProofs.Diagnostics.Editor
