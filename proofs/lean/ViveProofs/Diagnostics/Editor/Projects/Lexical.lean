-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Client
import ViveProofs.Inference.Origins.Package.Original

/-! Provenance of both checked lexical tokens in a configured package, given distinct registered work names. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects
open Vive.Editor
open Vive.Surface.Elaboration (workList)
open Inference.Origins (Local)
open Inference.Origins.Package (InUnit)
open Navigation (Bound)

/-- The configured loader's exact source file supplies the binder
    and its use in one original declaration. This covers ordinary
    functions and the locally renamed parameters of an implementation. -/
theorem Source.binding (h : Source p d fn) (b : Bound d fn pos sym)
    (names_ : Inference.Headers.UniqueNames (workList h.checked.units)) :
    InUnit h.file.parsed fn.decl.name.toSite (b.line,b.column) b.token := by
  obtain ⟨_,_,src⟩ := h.input.capture
  have listed : h.file.unit ∈ h.input.inputs.units := by rw [←h.checked.original]; exact h.file.member
  exact Inference.Origins.Package.binding src h.checked.run h.checked.elaboration listed h.file.syntax_ h.worker h.file.disk names_ b.local

theorem Source.exact_ (h : Source p d fn) (b : Bound d fn pos sym)
    (names_ : Inference.Headers.UniqueNames (workList h.checked.units)) :
    Inference.Origins.Tokens.Exact d.map.source (b.line,b.column) b.token := by
  obtain ⟨_,seen⟩ := h.parsed
  exact (h.binding b names_).exact_ (seen.read rfl)

end Projects

end ViveProofs.Diagnostics.Editor
