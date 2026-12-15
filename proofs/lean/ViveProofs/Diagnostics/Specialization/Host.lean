-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Image
import ViveProofs.Diagnostics.Host

/-! VC-018. Recover the exact frontend row responsible for a public, specialized host fault. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

/-- A visited activation and its declaration and fault row before
    checking and specialization. `accepted` describes where the
    input program was obtained. -/
structure Located (accepted : Program → Prop) (g : Checked) (name : String) (args : List HostInput)
    (fuel : Nat) (policy : RunPolicy) (msg : String) where
  host : HostSite g name args fuel policy msg
  program : Program
  supplied : accepted program
  source : Signatures.FaultAt program host.frame.proc.decl host.frame.pc

/-- The actual diagnostic contains the original instruction's
    location and the authored procedure name. The issuing frame
    separately identifies the specialized runtime symbol. -/
theorem Located.message (r : Located approved g name args fuel policy msg) :
    msg = s!"{r.source.line.location}: fault in procedure '{r.source.declaration.sourceName}'" := by
  have same := Option.some.inj (r.source.outputRow.symm.trans r.host.row.current)
  rw [r.source.location,same,←r.source.header.2.1]
  exact r.host.message

private theorem locate {accepted : Program → Prop} (run : Vive.Core.check p = .ok g)
    (submitted : accepted p)
    (site : HostSite g name args fuel policy msg) : Nonempty (Located accepted g name args fuel policy msg) := by
  obtain ⟨o,linked⟩ := check_bodies run
  obtain ⟨position⟩ := origin linked site.row
  exact ⟨⟨site,p,submitted,position⟩⟩

theorem host (checked : Vive.Core.check p = .ok g) (run : runHostObserved g name args fuel policy = .ok (report,regions))
    (fault : report.fault = some msg) : Nonempty (Located (Eq p) g name args fuel policy msg) := by
  obtain ⟨site⟩ := hostSite run fault
  exact locate checked rfl site

def FileSource (files : Vive.Source.Files) (p : Program) :=
  ∃ ds, Vive.Frontend.fromFiles files = .ok ds ∧ ds.program = p

theorem frontend (read : Vive.Compiler.fromFiles files = .ok g) :
    ∃ ds, Vive.Frontend.fromFiles files = .ok ds ∧ Vive.Core.check ds.program = .ok g := by
  obtain ⟨modules,raw,read⟩ := Result.bind_ok read
  obtain ⟨decls,linked,read⟩ := Result.bind_ok read
  obtain ⟨p,id_,read⟩ := Result.bind_ok read
  cases id_
  exact ⟨decls,by simp [Vive.Frontend.fromFiles,raw,linked,bind,Except.bind],read⟩

private theorem file (compiled : Vive.Compiler.fromFiles files = .ok g)
    (site : HostSite g name args fuel policy msg) : Nonempty (Located (FileSource files) g name args fuel policy msg) := by
  obtain ⟨d,parsed,checked⟩ := frontend compiled
  exact locate checked ⟨d,parsed,rfl⟩ site

/-- A host fault has a visited frame and an explicit row in a submitted declaration. -/
theorem fromFiles (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg) :
    Nonempty (Located (FileSource files) g name args fuel policy msg) := by
  obtain ⟨site⟩ := hostSite run fault
  exact file compiled site

theorem words (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runWordsObserved g name xs fuel = .ok report) (fault : report.fault = some msg) :
    runWords g name xs fuel = .error msg ∧ Nonempty (Located (FileSource files) g name (xs.map HostInput.word) fuel {} msg) := by
  obtain ⟨msg_,⟨site⟩⟩ := wordSite run fault
  exact ⟨msg_,file compiled site⟩

end ViveProofs.Diagnostics.Specialization
