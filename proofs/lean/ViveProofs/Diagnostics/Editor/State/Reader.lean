-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Frames
import ViveProofs.Diagnostics.Editor.Execution

/-! The file reader retains the supplied document even after reporting errors. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

open Returned

local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

theorem physical (ok : Returned (Vive.Editor.physical d tab library?) u i v) : i.doc = d := by
  unfold Vive.Editor.physical at ok
  obtain ⟨providers,_,_,ok⟩ := then_.mp ok
  obtain ⟨files,_,_,ok⟩ := then_.mp ok
  simp only [proceed] at ok
  obtain ⟨infos,_,_,ok⟩ := then_.mp ok
  repeat' first
    | cases (given.mp ok).1; simp only [methods,frames,types,headers]
    | split at ok


end State

end ViveProofs.Diagnostics.Editor
