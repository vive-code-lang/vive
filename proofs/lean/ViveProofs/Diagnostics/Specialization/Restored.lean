-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Submitted
import ViveProofs.Diagnostics.Captured.Snapshot

/-! VC-018. Faults of a restored project with populated nominal import scopes. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Captured (Textual Literal)

def rendered (path : String) (number : Nat) (worker : String) :=
  let location := s!"{path}:{number}"
  s!"{location}: fault in procedure '{worker}'"

theorem Capture.command (c : Capture files site) (mode : Captured.Reads c.snapshot c.path) :
    Nonempty (Captured.Command c.snapshot c.path c.text c.original.index site.line) :=
  Captured.fromModule c.original mode c.loaded

theorem Capture.textual (c : Capture files site) (mode : Textual c.snapshot c.path c.text) :
    Nonempty (Literal c.path c.text site.line) := by
  obtain ⟨cmd⟩ := c.command mode.toReads
  exact cmd.textual mode

def Authored.atLine (r : Authored files g name args fuel policy msg) :=
  ∃ source : Literal r.source.path r.source.text r.issued.source.line,
    msg = rendered r.source.path source.instruction.original.number r.issued.host.frame.proc.decl.name

theorem Authored.textual (r : Authored files g name args fuel policy msg)
    (mode : Textual r.source.snapshot r.source.path r.source.text) : r.atLine := by
  obtain ⟨src⟩ := r.source.textual mode
  exact ⟨src,by simp only [rendered,←src.instruction.address]; exact r.issued.message⟩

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
theorem restored (format : Captured.standalone texts) (read : (Captured.snapshot texts deps).restore #[] = .ok files)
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
