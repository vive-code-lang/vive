-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Binding
import ViveProofs.Typing.Producer.Configurations
import ViveProofs.Supplied.Snapshot

/-! A supplied provider and its lexical client compile under one
    configuration. Their concrete selections inherit the same typing
    guarantee as a direct file selection. -/
namespace ViveProofs.Typing.Producer.IssuedProjection
open Vive.Core Vive.Compiler.Coverage

private theorem form (accepted : ProviderSource.admit fs cfg = .ok source) : source.configure = cfg := by
  unfold ProviderSource.admit at accepted
  obtain ⟨_,_,accepted⟩ := Result.bind_ok accepted
  obtain ⟨_,_,accepted⟩ := Result.bind_ok accepted
  obtain ⟨_,_,accepted⟩ := Result.bind_ok accepted
  cases accepted; rfl

theorem CompilerLaw.bound (law : CompilerLaw) (keep : KeepsProcedures cfg)
    (accepted : ProviderSource.admit fs cfg = .ok provider)
    (linked : provider.bind client = .ok input) : SelectionsTyped input.program := by
  obtain ⟨link⟩ := ProviderSource.binding linked
  have ok := link.checked
  rw [form accepted] at ok
  intro roots g named
  exact law keep ok

theorem CompilerLaw.snapshot (law : CompilerLaw) {s : Supplied.Snapshot o} (compiled : s.compile = .ok input) :
    SelectionsTyped input.program := by
  cases o
  · rw [Supplied.Snapshot.compile] at compiled
    obtain ⟨_,ok,compiled⟩ := Result.bind_ok compiled
    obtain ⟨_,_,bound⟩ := Result.bind_ok compiled
    exact law.bound plain ok bound
  obtain ⟨_,_,ok,_⟩ := Supplied.Snapshot.standalone compiled
  exact law.files plain ok

end ViveProofs.Typing.Producer.IssuedProjection

