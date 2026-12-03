-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Restored

/-! VC-018. From the reported host fault to the precise command, enclosing declaration and file line. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Captured (Plain Literal)

theorem Capture.literal (c : Capture files site) (mode : Plain c.snapshot c.path c.text) :
    Nonempty (Literal c.path c.text site.line) := c.textual mode.textual

theorem Authored.literal (r : Authored files g name args fuel policy msg)
    (mode : Plain r.source.snapshot r.source.path r.source.text) :
    ∃ source : Literal r.source.path r.source.text r.issued.source.line,
      source.declared r.issued.source.declaration.sourceName ∧
      msg = rendered r.source.path source.instruction.original.number r.issued.source.declaration.sourceName :=
  r.textual mode.textual

/-- A host fault of a snapshot of physical Core files identifies an
    exact physical source row, or originates in the bundled key
    library. The source branch includes the numbered Unicode sentence
    and the header and end rows that enclose it. -/
theorem physical_origin (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg)
    (format : ∀ path text, (path,text) ∈ files.texts → Plain files path text) :
    ∃ r : Authored files g name args fuel policy msg, (r.source.snapshot = KeySources.files ∧ Nonempty (Dependency g name)) ∨
      r.source.snapshot = files ∧ ∃ source : Literal r.source.path r.source.text r.issued.source.line,
        source.declared r.issued.source.declaration.sourceName ∧
        msg = rendered r.source.path source.instruction.original.number r.issued.source.declaration.sourceName :=
  textual (fun p t m => (format p t m).textual) compiled run fault

theorem physical (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg)
    (format : ∀ path text, (path,text) ∈ files.texts → Plain files path text) :
    ∃ r : Authored files g name args fuel policy msg, r.source.snapshot = KeySources.files ∨
      r.source.snapshot = files ∧ ∃ source : Literal r.source.path r.source.text r.issued.source.line,
        source.declared r.issued.source.declaration.sourceName ∧
        msg = rendered r.source.path source.instruction.original.number r.issued.source.declaration.sourceName := by
  obtain ⟨r,case_⟩ := physical_origin compiled run fault format
  exact ⟨r,case_.imp_left And.left⟩

theorem standalone {xs : List (String × String)} {path : String} (ok : CoreSyntax.File.standalone text) :
    Plain {texts := xs} path text := by exact ⟨⟨by simp,by simp⟩,by simp,ok⟩

/-- Without any selected, reachable structural-key operand the fault
    belongs to a literal source line of the submitted physical files. -/
theorem physical_submitted (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg)
    (own : ¬Nonempty (Dependency g name)) (format : ∀ path text, (path,text) ∈ files.texts → Plain files path text) :
    ∃ r : Authored files g name args fuel policy msg, r.source.snapshot = files ∧
      ∃ source : Literal r.source.path r.source.text r.issued.source.line,
        source.declared r.issued.source.declaration.sourceName ∧
        msg = rendered r.source.path source.instruction.original.number r.issued.source.declaration.sourceName := by
  obtain ⟨r,where_⟩ := physical_origin compiled run fault format
  exact ⟨r,where_.resolve_left (fun h => own h.2)⟩

theorem single_file (format : CoreSyntax.File.standalone text)
    (compiled : Vive.Compiler.fromFiles {texts := [(path,text)]} = .ok g) (own : noKeys g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg) :
    ∃ r : Authored {texts := [(path,text)]} g name args fuel policy msg, ∃ source : Literal path text r.issued.source.line,
      source.declared r.issued.source.declaration.sourceName ∧
      msg = rendered path source.instruction.original.number r.issued.source.declaration.sourceName := by
  obtain ⟨r,eq,source⟩ := physical_submitted compiled run fault (noKeys.independent own) (by
    intro p t m
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    exact standalone format)
  have item := r.source.captured
  rw [eq] at item
  obtain ⟨p,t⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? item))
  rw [p,t] at source
  exact ⟨r,source⟩

end ViveProofs.Diagnostics.Specialization
