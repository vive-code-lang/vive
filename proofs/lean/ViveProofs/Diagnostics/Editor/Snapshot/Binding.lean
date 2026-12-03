-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Execution
import Vive.Source.Module
import Vive.Core.Result.Lists

/-! Binding files and their frame imports preserves the snapshot texts. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

open Vive.Core.Result

private theorem named (ok : Files.bindFileNames start = .ok out) : out.texts = start.texts := by
  simp only [Files.bindFileNames,pure_bind] at ok
  split at ok
  · cases ok; rfl
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,iteration,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  refine forIn_inv iteration (fun fs => fs.texts = start.texts) rfl ?_
  rintro ⟨file,src⟩ _ prev step kept ok
  repeat' first
    | (cases Except.ok.inj ok; exact kept)
    | obtain ⟨_,_,ok⟩ := bind_ok ok
    | simp only [pure_bind] at ok
    | split at ok

private theorem choice {cond : Prop} [Decidable cond] {l r : Except String α}
    (ok : (if cond then l else r) = .ok v) : l = .ok v ∨ r = .ok v := by split at ok <;> simp [ok]

theorem bound (ok : Files.bindFrameImports start focus calls symbol types = .ok out) : out.texts = start.texts := by
  unfold Files.bindFrameImports at ok
  obtain ⟨_,names,ok⟩ := bind_ok ok
  have kept := named names
  rcases choice ok with done | ok
  · cases Except.ok.inj done; exact kept
  repeat' obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact kept

end Capture

end ViveProofs.Diagnostics.Editor
