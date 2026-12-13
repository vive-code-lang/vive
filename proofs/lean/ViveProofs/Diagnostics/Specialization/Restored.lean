-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Submitted
import ViveProofs.Diagnostics.Captured.Snapshot
import ViveProofs.Diagnostics.Captured.Spelling

/-! VC-018. Faults of a restored project with populated nominal import scopes. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Captured (Textual Literal)

def rendered (path : String) (number : Nat) (procedure : String) :=
  let location := s!"{path}:{number}"
  s!"{location}: fault in procedure '{procedure}'"

theorem Capture.command (c : Capture files site) (mode : Captured.Reads c.snapshot c.path) :
    Nonempty (Captured.Command c.snapshot c.path c.text c.original.index site.line) :=
  Captured.fromModule c.original mode c.loaded

theorem Capture.textual (c : Capture files site) (mode : Textual c.snapshot c.path c.text) :
    Nonempty (Literal c.path c.text site.line) := by
  obtain ⟨cmd⟩ := c.command mode.toReads
  exact cmd.textual mode

theorem Authored.identity (r : Authored files g root args fuel policy msg) :
    Captured.Name r.source.original.declaration r.issued.source.declaration.sourceName :=
  .worker r.source.original.worker

def Authored.atLine (r : Authored files g name args fuel policy msg) :=
  ∃ source : Literal r.source.path r.source.text r.issued.source.line,
    source.declared r.issued.source.declaration.sourceName ∧
    msg = rendered r.source.path source.instruction.original.number r.issued.source.declaration.sourceName

theorem Authored.textual (r : Authored files g name args fuel policy msg)
    (mode : Textual r.source.snapshot r.source.path r.source.text) : r.atLine := by
  obtain ⟨cmd,name_⟩ := Captured.source r.source.original mode.toReads r.source.loaded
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
    ∃ r : Authored files g name args fuel policy msg,
      (r.source.snapshot = KeySources.files ∧ Nonempty (Dependency g name)) ∨ (r.source.snapshot = files ∧ r.atLine) := by
  obtain ⟨r,required_⟩ := captured compiled run fault
  refine ⟨r,?_⟩
  rcases r.dependency required_ with own|lib
  · have ready : Textual.all r.source.snapshot := by rwa [own]
    exact .inr ⟨own,r.textual (ready _ _ (List.mem_of_getElem? r.source.captured))⟩
  · exact .inl lib

/-- Restore a physical Core project against its supplied import edges
    and run a checked entry. In the absence of reachable key operands,
    the fault comes from the file at the exact input ordinal, on a
    literal physical line between the original header and closing end. -/
theorem restored (format : Captured.standalone texts) (read : (Captured.snapshot texts deps).bindFrameImports = .ok files)
    (compiled : Vive.Compiler.fromFiles files = .ok g) (no : ¬Nonempty (Dependency g name))
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg) :
    ∃ r : Authored files g name args fuel policy msg, r.source.snapshot = files ∧
      texts[r.source.ordinal]? = some (r.source.path,r.source.text) ∧ r.atLine := by
  obtain ⟨order,all⟩ := Captured.restored format read
  obtain ⟨r,h⟩ := textual all compiled run fault
  obtain ⟨own,pos⟩ := h.resolve_left (fun lib => no lib.2)
  have item := r.source.captured
  rw [own,order] at item
  exact ⟨r,own,item,pos⟩

end ViveProofs.Diagnostics.Specialization
