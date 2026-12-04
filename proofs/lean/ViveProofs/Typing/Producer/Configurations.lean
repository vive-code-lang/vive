-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.IssuedProjection
import Vive.Core.HostOwned

/-! Binding host metadata preserves the procedures produced by declaration
    elaboration, so the compiler typing law applies with or without grants. -/
namespace ViveProofs.Typing.Producer.IssuedProjection

open Vive.Core

theorem grants (metadata : String) : KeepsProcedures (HostOwned.bindMetadata metadata) := by
  intro p raw h
  unfold HostOwned.bindMetadata at h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  unfold HostOwned.bind at h
  dsimp only at h
  split at h
  · simp only [pure_bind] at h
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h; rfl
  contradiction

theorem configured (metadata : Option String) : KeepsProcedures (metadata.elim pure HostOwned.bindMetadata) := by
  cases metadata
  · exact plain
  · exact grants _

end ViveProofs.Typing.Producer.IssuedProjection

