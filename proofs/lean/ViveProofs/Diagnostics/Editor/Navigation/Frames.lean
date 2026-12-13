-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Merge
import ViveProofs.Diagnostics.Editor.Navigation.Scalar
import ViveProofs.Diagnostics.Editor.Snapshot.Roots
import ViveProofs.Diagnostics.Editor.State.Frames

/-! Typed uses in a mixed frame index come from the value frontend actually selected by frame lowering. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Returned
open Vive.Surface (Frontend)

@[simp] theorem header_uses (i : Index) : (i.headers docs names visibleCalls).uses = i.uses :=
  congrArg State.Anchors.uses (State.headers_anchors i)

@[simp] theorem frame_uses (i : Index) : (i.frames procs).uses = i.uses :=
  congrArg State.Anchors.uses (State.frames_anchors i)

@[simp] theorem type_uses (i : Index) : (i.frameTypes docs units rs orig).uses = i.uses :=
  congrArg State.Anchors.uses (State.types_anchors i)

@[simp] theorem method_uses (i : Index) : (i.methodUses units orig).uses = i.uses := rfl

def program (f : Frontend) : Vive.Surface.Program := {toFrontend := f}

theorem physical {idx : Index} (run : Returned (Vive.Editor.physical doc files library?) u idx v) :
    idx.uses = {} := by
  unfold Vive.Editor.physical at run
  obtain ⟨providers,_,_,run⟩ := then_.mp run
  obtain ⟨data,_,_,run⟩ := then_.mp run
  simp only [proceed] at run
  obtain ⟨infos,_,_,run⟩ := then_.mp run
  repeat' first
    | cases (given.mp run).1; simp only [frame_uses,method_uses,type_uses,header_uses]
    | split at run

end Navigation

end ViveProofs.Diagnostics.Editor
