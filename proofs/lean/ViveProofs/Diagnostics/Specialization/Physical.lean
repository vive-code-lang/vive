-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Capture
import ViveProofs.Diagnostics.Captured.Physical

/-! VC-018. From the reported host fault to the precise command, enclosing declaration and file line. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Captured (Plain Literal)

theorem Capture.command (c : Capture files site) (mode : Captured.Reads c.snapshot c.path) :
    Nonempty (Captured.Command c.snapshot c.path c.text c.original.index site.line) :=
  Captured.fromModule c.original mode c.loaded

theorem Capture.literal (c : Capture files site) (mode : Plain c.snapshot c.path c.text) :
    Nonempty (Literal c.path c.text site.line) := by
  obtain ⟨cmd⟩ := c.command mode.toReads
  exact cmd.literal mode

def rendered (path : String) (number : Nat) (worker : String) :=
  let location := s!"{path}:{number}"
  s!"{location}: fault in procedure '{worker}'"

theorem Authored.literal (r : Authored files g name args fuel policy msg)
    (mode : Plain r.source.snapshot r.source.path r.source.text) :
    ∃ source : Literal r.source.path r.source.text r.issued.source.line,
      msg = rendered r.source.path source.instruction.original.number r.issued.host.frame.proc.decl.name := by
  obtain ⟨src⟩ := r.source.literal mode
  exact ⟨src,by simp only [rendered,←src.instruction.address]; exact r.issued.message⟩

/-- A host fault of a snapshot of physical Core files identifies an
    exact physical source row, or originates in the bundled key
    library. The source branch includes the numbered Unicode sentence
    and the header and end rows that enclose it. -/
theorem physical (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg)
    (format : ∀ path text, (path,text) ∈ files.texts → Plain files path text) :
    ∃ r : Authored files g name args fuel policy msg, r.source.snapshot = KeySources.files ∨
      r.source.snapshot = files ∧ ∃ source : Literal r.source.path r.source.text r.issued.source.line,
        msg = rendered r.source.path source.instruction.original.number r.issued.host.frame.proc.decl.name := by
  obtain ⟨r⟩ := authored compiled run fault
  refine ⟨r,?_⟩
  rcases r.source.input with own|lib
  · have at_ := r.source.captured
    rw [own] at at_
    have mode := format _ _ (List.mem_of_getElem? at_)
    exact .inr ⟨own,r.literal (own.symm ▸ mode)⟩
  · exact .inl lib

theorem standalone {xs : List (String × String)} {path : String} (ok : CoreSyntax.File.standalone text) :
    Plain {texts := xs} path text := by exact ⟨⟨by simp,by simp⟩,by simp,ok⟩

end ViveProofs.Diagnostics.Specialization
