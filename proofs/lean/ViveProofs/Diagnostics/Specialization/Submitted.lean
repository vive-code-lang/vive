-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Capture
import ViveProofs.Diagnostics.Specialization.Requests

/-! Which snapshot actually supplied the observed fault, accounting for reachable structural-key operands. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

private theorem build (site : HostSite g name args fuel policy msg)
    (allowed : snapshot = files ∨ snapshot = KeySources.files)
    (parsed : Vive.Frontend.fromFiles snapshot = .ok ds)
    (issued : Signatures.FaultAt ds.program site.frame.proc.decl site.frame.pc) :
    ∃ r : Authored files g name args fuel policy msg, r.issued.host = site ∧ r.source.snapshot = snapshot := by
  have src : FileSource files ds.program := ⟨_,_,allowed,parsed,rfl⟩
  obtain ⟨c,eq⟩ := Capture.make issued allowed parsed rfl
  exact ⟨⟨⟨site,_,src,issued⟩,c⟩,rfl,eq⟩

def Authored.required (r : Authored files g name args fuel policy msg) :=
  r.source.snapshot = files ∨ (r.source.snapshot = KeySources.files ∧ r.issued.host.row.recheck.keys ≠ [])

theorem demand (compiled : Vive.Compiler.fromFiles files = .ok g) (site : HostSite g name args fuel policy msg) :
    ∃ r : Authored files g name args fuel policy msg, r.issued.host = site ∧ r.required := by
  obtain ⟨ds,parsed,checked⟩ := frontend compiled
  obtain ⟨o,accepted⟩ := check_bodies checked
  by_cases no : site.row.recheck.keys = []
  · obtain ⟨src⟩ := keyless accepted site.row no
    obtain ⟨r,same,own⟩ := build site (.inl rfl) parsed src
    exact ⟨r,same,.inl own⟩
  obtain ⟨p,inp,⟨src⟩⟩ := origin accepted site.row
  cases inp with
  | submitted =>
    obtain ⟨r,same,own⟩ := build site (.inl rfl) parsed src
    exact ⟨r,same,.inl own⟩
  | bundled read =>
    obtain ⟨r,same,lib⟩ := build (files := files) site (.inr rfl) read src
    exact ⟨r,same,.inr ⟨lib,by rw [same]; exact no⟩⟩

theorem Authored.dependency {r : Authored files g name args fuel policy msg} (input : r.required) :
    r.source.snapshot = files ∨ (r.source.snapshot = KeySources.files ∧ Nonempty (Dependency g name)) :=
  input.imp_right (fun ⟨h,used⟩ => ⟨h,Specialization.required r.issued.host.row.selected used⟩)

/-- Either the fault belongs to the submitted files, or its source
    is the library and a selected worker actually uses a structural
    key operation on a reachable instruction. -/
theorem captured (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg) :
    ∃ r : Authored files g name args fuel policy msg, r.required := by
  obtain ⟨site⟩ := hostSite run fault
  obtain ⟨r,_,actual⟩ := demand compiled site
  exact ⟨r,actual⟩

theorem submitted (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg)
    (own : ¬Nonempty (Dependency g name)) :
    ∃ r : Authored files g name args fuel policy msg, r.source.snapshot = files := by
  obtain ⟨r,needed⟩ := captured compiled run fault
  rcases r.dependency needed with own|⟨_,used⟩
  · exact ⟨r,own⟩
  exact (own used).elim

end ViveProofs.Diagnostics.Specialization
