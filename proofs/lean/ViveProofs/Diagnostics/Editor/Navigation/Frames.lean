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

def table (i : Index) (f : Frontend) := (surfaceHeader i.doc f.graph).scalarMembers (program f)

theorem values (i : Index) (f : Frontend) (hit : lookup p sym (i.frameValues f)) :
    lookup p sym i ∨ targets (program f) i.doc p sym := by
  change (i.uses.insertMany (table i f).uses)[p]? = some sym at hit
  rw [merged] at hit
  cases known : (table i f).uses[p]? with
  | none => left; simpa [known] using hit
  | some found =>
    have found_ : found = sym := by simpa [known] using hit
    cases found_
    exact .inr (root known)

theorem optional (i : Index) (fs : Option Frontend) (hit : lookup p sym (fs.elim i i.frameValues)) (empty : i.uses = {}) :
    ∃ f, fs = some f ∧ targets (program f) i.doc p sym := by
  cases fs with
  | none => simp [lookup,empty] at hit
  | some f =>
    rcases values i f hit with old | new_
    · simp [lookup,empty] at old
    · exact ⟨_,rfl,new_⟩

def Mixed (d : Document) (graph : Option Vive.Surface.ModuleGraph) (p : Pos) (sym : Symbol) :=
  ∃ g f, graph = some g ∧ Capture.FromGraph g f ∧ targets (program f) d p sym

theorem physical {idx : Index} (run : Returned (Vive.Editor.physical doc files graph library?) u idx v)
    (hit : lookup p sym idx) : Mixed doc graph p sym := by
  unfold Vive.Editor.physical at run
  obtain ⟨providers,_,_,run⟩ := then_.mp run
  obtain ⟨⟨data,fs⟩,_,loaded,run⟩ := then_.mp run
  simp only [proceed] at run
  obtain ⟨infos,_,_,run⟩ := then_.mp run
  repeat' first
    | cases (given.mp run).1; simp only [lookup,frame_uses,method_uses,type_uses] at hit
    | split at run
  all_goals
    obtain ⟨f,eq,origin_⟩ := optional _ _ hit (by simp)
    obtain ⟨g,selected,read⟩ := (Capture.loadEntry loaded).2 f eq
    exact ⟨g,f,selected,read,by simpa only [State.headers] using origin_⟩


end Navigation

end ViveProofs.Diagnostics.Editor
