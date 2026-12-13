-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Filesystem.Host
import ViveProofs.Diagnostics.Debug.Export.Placement

/-! Source bytes behind fault directives of an actual command-line file compilation and native export. -/
namespace ViveProofs.Diagnostics.Filesystem
open Vive.Core

open Editor (Returned)
open Debug (destination)
open Debug.Export (Selector Stream Receipt)
open Native
open Vive.Compiler.Rendered (Request)
open Optimizer.Workers (SelectedFrame)

theorem exported (load : Returned (Vive.Compiler.load path (choices := choices)) u g v)
    (made : renderExport g root symbol trusted placement policy opts = .ok out)
    (enabled : opts.debugInfo = some debug) (stepping : debug.stepping) :
    ∃ h : Input path choices u g v,
      ∃ r : Receipt h.files g (Debug.Export.single symbol trusted placement policy opts) root out .direct, r.Streams debug := by
  obtain ⟨input⟩ := load_iff.mp load
  exact ⟨input,Debug.Export.direct input.checked made enabled stepping⟩

theorem grouped {req : Request} (load : Returned (Vive.Compiler.load path (choices := choices)) u g v)
    (made : req.emit g root = .ok out) (enabled : req.options.optimizer.debugInfo = some debug) (stepping : debug.stepping) :
    ∃ h : Input path choices u g v, ∃ r : Receipt h.files g req root out, r.Streams debug := by
  obtain ⟨input⟩ := load_iff.mp load
  exact ⟨input,Debug.Export.compiled input.checked made enabled stepping⟩

variable {h : Input path choices u g v} {r : Receipt h.files g req root out mode}
  {w : WorkerPlan} {debug : DebugInfo} (s : Stream r w debug) {f : SelectedFrame w.proc w.storedWords}

/-- A physical fault marker in the actual exported C is anchored in
    the text returned by the loader. The module and literal command
    are reconstructed for ordinary Core source files. -/
theorem marker (belongs : f ∈ w.bodies) (retained : (.fault,pc) ∈ s.code) :
    ∃ src : Specialization.Source h.files g root w.proc.decl pc,
      s.shows f pc (destination debug src.site.line.location) ∧
      ((src.capture.snapshot = h.files ∧ LexicalBytes h.files src.capture.path src.capture.text ∧
        (CoreSyntax.File.standalone src.capture.text → s.Marker f src)) ∨
        (src.capture.snapshot = KeySources.files ∧ Nonempty (Specialization.Dependency g root))) := by
  obtain ⟨src,shown⟩ := s.fault belongs retained
  refine ⟨src,shown,?_⟩
  rcases src.required with actual|library
  · obtain ⟨bytes,raw⟩ := h.document src.capture actual
    exact .inl ⟨actual,bytes,fun fmt => s.physical src shown (raw fmt)⟩
  · exact .inr library

theorem loaded_marker (belongs : f ∈ w.bodies) (retained : (.fault,pc) ∈ s.code)
    (no : ¬Nonempty (Specialization.Dependency g root)) :
    ∃ src : Specialization.Source h.files g root w.proc.decl pc, src.capture.snapshot = h.files ∧
      LexicalBytes h.files src.capture.path src.capture.text ∧ (CoreSyntax.File.standalone src.capture.text → s.Marker f src) := by
  obtain ⟨src,_,where_⟩ := marker s belongs retained
  exact ⟨src,where_.resolve_right (fun dep => no dep.2)⟩

end ViveProofs.Diagnostics.Filesystem
