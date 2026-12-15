-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Capture
import ViveProofs.Diagnostics.Captured.Snapshot
import ViveProofs.Diagnostics.Captured.Spelling

/-! VC-018. Faults of a restored project with populated nominal import scopes. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Captured (Textual Literal)

def rendered (path : String) (number : Nat) (procedure : String) :=
  let location := s!"{path}:{number}"
  s!"{location}: fault in procedure '{procedure}'"

theorem Capture.command (c : Capture files site) :
    Nonempty (Captured.Command files c.path c.text c.original.index site.line) :=
  Captured.fromModule c.original c.loaded

theorem Capture.textual (c : Capture files site) (mode : Textual files c.path c.text) :
    Nonempty (Literal c.path c.text site.line) := by
  obtain ⟨cmd⟩ := c.command
  exact cmd.textual mode

theorem Authored.identity (r : Authored files g root args fuel policy msg) :
    Captured.Name r.source.original.declaration r.issued.source.declaration.sourceName :=
  .worker r.source.original.worker

def Authored.atLine (r : Authored files g name args fuel policy msg) :=
  ∃ source : Literal r.source.path r.source.text r.issued.source.line,
    source.declared r.issued.source.declaration.sourceName ∧
    msg = rendered r.source.path source.instruction.original.number r.issued.source.declaration.sourceName

theorem Authored.textual (r : Authored files g name args fuel policy msg)
    (mode : Textual files r.source.path r.source.text) : r.atLine := by
  obtain ⟨cmd,name_⟩ := Captured.source r.source.original r.source.loaded
  obtain ⟨src,same⟩ := cmd.linked mode
  exact ⟨src,src.name (same name_),by simp only [rendered,←src.instruction.address]; exact r.issued.message⟩

/-- For a plain identifier the fault text names the procedure token
    in the original physical header, including after alias linking. -/
theorem Authored.identifier (r : Authored files g root args fuel policy msg) (src : r.atLine) :
    ∃ l : Literal r.source.path r.source.text r.issued.source.line, ∃ p, l.source.procedure = some p ∧
      CoreSyntax.Header.Declared l.source.header.words p ∧ (CoreSyntax.Header.Name p.name →
        msg = rendered r.source.path l.instruction.original.number p.name) := by
  obtain ⟨l,⟨p,found,header,token⟩,shown⟩ := src
  exact ⟨l,p,found,header,fun valid => (token.identifier valid) ▸ shown⟩

/-- The source inventory can include nominal information computed
    from the original texts when assembling a multi-file snapshot. -/
theorem textual (all : Textual.all files) (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg) :
    ∃ r : Authored files g name args fuel policy msg, r.atLine := by
  obtain ⟨r⟩ := authored compiled run fault
  exact ⟨r,r.textual (all _ _ (List.mem_of_getElem? r.source.captured))⟩

/-- The original ordered texts retain the issuing file at its recorded ordinal. -/
theorem restored (format : Captured.standalone texts) (read : (Captured.snapshot texts deps).bindFrameImports = .ok files)
    (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg) :
    ∃ r : Authored files g name args fuel policy msg,
      texts[r.source.ordinal]? = some (r.source.path,r.source.text) ∧ r.atLine := by
  obtain ⟨order,all⟩ := Captured.restored format read
  obtain ⟨r,pos⟩ := textual all compiled run fault
  have item := r.source.captured
  rw [order] at item
  exact ⟨r,item,pos⟩

end ViveProofs.Diagnostics.Specialization
