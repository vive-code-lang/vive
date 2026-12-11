-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Scalar
import ViveProofs.Diagnostics.Editor.State.Frames
import ViveProofs.Diagnostics.Editor.Execution

/-! The physical and Surface readers retain the supplied document even after reporting errors. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

open Returned

local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

theorem surface (ok : Returned (Vive.Editor.surface d graph provider tab) u i v) : i.doc = d := by
  unfold Vive.Editor.surface at ok
  simp only [bind_pure,proceed] at ok
  rcases caught ok with ok | ⟨_,_,ok⟩
  · obtain ⟨p,t,_,ok⟩ := then_.mp ok
    cases (given.mp ok).1
    simp only [State.scalarMembers,State.surfaceHeader]
  · cases (given.mp ok).1
    simp only [State.surfaceHeader]

@[simp] theorem optional {fs : Option Vive.Surface.Frontend} (idx : Index) :
    (fs.elim idx idx.frameValues).doc = idx.doc := by cases fs <;> rfl

theorem physical (ok : Returned (Vive.Editor.physical d tab graph) u i v) : i.doc = d := by
  unfold Vive.Editor.physical at ok
  cases graph <;> simp only [proceed] at ok
  case' some graph =>
    obtain ⟨⟨_,places,fs⟩,_,_,ok⟩ := then_.mp ok
    simp only [proceed] at ok
  all_goals
    obtain ⟨files,w,_,ok⟩ := then_.mp ok
    obtain ⟨infos,_,_,ok⟩ := then_.mp ok
    repeat' first
      | cases (given.mp ok).1; simp only [frames,types,optional,headers]
      | split at ok


end State

end ViveProofs.Diagnostics.Editor
