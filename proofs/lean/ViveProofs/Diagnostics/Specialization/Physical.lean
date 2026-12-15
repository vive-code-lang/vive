-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Restored

/-! VC-018. From the reported host fault to the precise command, enclosing declaration and file line. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Captured (Plain Literal)

theorem Capture.literal (c : Capture files site) (mode : Plain files c.path c.text) :
    Nonempty (Literal c.path c.text site.line) := c.textual mode.textual

theorem Authored.literal (r : Authored files g name args fuel policy msg)
    (mode : Plain files r.source.path r.source.text) :
    ∃ source : Literal r.source.path r.source.text r.issued.source.line,
      source.declared r.issued.source.declaration.sourceName ∧
      msg = rendered r.source.path source.instruction.original.number r.issued.source.declaration.sourceName :=
  r.textual mode.textual

/-- A fault in physical Core identifies a numbered source row and its enclosing declaration. -/
theorem physical (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg)
    (format : ∀ path text, (path,text) ∈ files.texts → Plain files path text) :
    ∃ r : Authored files g name args fuel policy msg, ∃ source : Literal r.source.path r.source.text r.issued.source.line,
      source.declared r.issued.source.declaration.sourceName ∧
      msg = rendered r.source.path source.instruction.original.number r.issued.source.declaration.sourceName := by
  obtain ⟨r⟩ := authored compiled run fault
  exact ⟨r,r.literal (format _ _ (List.mem_of_getElem? r.source.captured))⟩

theorem standalone {xs : List (String × String)} {path : String} (ok : CoreSyntax.File.direct text) :
    Plain {texts := xs} path text := ⟨by simp,ok⟩

theorem single_file (format : CoreSyntax.File.direct text)
    (compiled : Vive.Compiler.fromFiles {texts := [(path,text)]} = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg) :
    ∃ r : Authored {texts := [(path,text)]} g name args fuel policy msg, ∃ source : Literal path text r.issued.source.line,
      source.declared r.issued.source.declaration.sourceName ∧
      msg = rendered path source.instruction.original.number r.issued.source.declaration.sourceName := by
  obtain ⟨r,source⟩ := physical compiled run fault (by
    intro p t m
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    exact standalone format)
  have item := r.source.captured
  obtain ⟨p,t⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? item))
  rw [p,t] at source
  exact ⟨r,source⟩

end ViveProofs.Diagnostics.Specialization
