-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Host
import ViveProofs.CoreSyntax.Linked.Source
import ViveProofs.Surface.Frontend

/-! VC-018. From the observed host fault to the input module declaration before layout resolution and typing. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

private theorem selected {files : Vive.Source.Files} (load : files.modules = .ok modules) (has : unit ∈ modules) :
    ∃ (i : Nat) (path text : String), modules[i]? = some unit ∧ files.texts[i]? = some (path,text) ∧
      files.moduleAt path text = .ok unit := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp has
  have items := (Surface.modules_iff files _).mp load
  have eq := congrArg (fun xs : List (Result Vive.Source.Module) => xs[i]?) items
  simp only [List.getElem?_map,hit,Option.map_some] at eq
  obtain ⟨⟨path,text⟩,capture,read⟩ := Option.map_eq_some'.mp eq
  exact ⟨i,path,text,hit,capture,read⟩

/-- The original snapshot member that supplied the typed row. Its
    ordinal disambiguates entries that have the same path. -/
structure Capture (files : Vive.Source.Files) (site : Signatures.FaultAt p d pc) where
  snapshot : Vive.Source.Files
  input : snapshot = files ∨ snapshot = KeySources.files
  modules : List Vive.Source.Module
  collected : snapshot.modules = .ok modules
  declarations : Vive.Frontend.SourceDeclarations
  parsed : Vive.Frontend.declarations modules = .ok declarations
  program : declarations.program = p
  original : CoreSyntax.Linked.SourceFault modules site.declaration site.index site.line
  ordinal : Nat
  path : String
  text : String
  member : modules[ordinal]? = some original.unit
  captured : snapshot.texts[ordinal]? = some (path,text)
  loaded : snapshot.moduleAt path text = .ok original.unit

theorem Capture.make {snapshot : Vive.Source.Files} (site : Signatures.FaultAt p d pc) (allowed : snapshot = files ∨ snapshot = KeySources.files)
    (parsed : Vive.Frontend.fromFiles snapshot = .ok decls) (eq : decls.program = p) :
    ∃ c : Capture files site, c.snapshot = snapshot := by
  obtain ⟨modules,read,linked⟩ := Result.bind_ok parsed
  have in_ : site.declaration ∈ decls.program.procs := by rw [eq]; exact site.member
  obtain ⟨origin⟩ := CoreSyntax.Linked.declarations_fault linked in_ site.inputRow site.spelling
  obtain ⟨i,path,text,has,src,loaded⟩ := selected read origin.member
  exact ⟨⟨snapshot,allowed,modules,read,decls,linked,eq,origin,i,path,text,has,src,loaded⟩,rfl⟩

structure Authored (files : Vive.Source.Files) (g : Checked) (name : String) (args : List HostInput)
    (fuel : Nat) (policy : RunPolicy) (msg : String) where
  issued : Located (FileSource files) g name args fuel policy msg
  source : Capture files issued.source

theorem Located.authored (r : Located (FileSource files) g name args fuel policy msg) :
    Nonempty (Authored files g name args fuel policy msg) := by
  obtain ⟨snapshot,decls,allowed,parsed,eq⟩ := r.supplied
  obtain ⟨orig,_⟩ := Capture.make r.source allowed parsed eq
  exact ⟨⟨r,orig⟩⟩

theorem Authored.message (r : Authored files g name args fuel policy msg) :
    let src := r.source.original
    let loc := (Vive.Frontend.locatedLine (src.unit.file.getD "") src.line).location
    (Vive.Source.statement src.line.words).2 = ["fault"] ∧
      msg = s!"{loc}: fault in procedure '{r.issued.source.declaration.sourceName}'" := by
  refine ⟨r.source.original.explicit_,?_⟩
  rw [←r.source.original.location]
  exact r.issued.message

/-- Trace an observed host fault to the issuing activation, exact
    selected file, original module declaration and command. -/
theorem authored (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg) :
    Nonempty (Authored files g name args fuel policy msg) := by
  obtain ⟨r⟩ := fromFiles compiled run fault
  exact r.authored

theorem authored_words (compiled : Vive.Compiler.fromFiles files = .ok g)
    (run : runWordsObserved g name xs fuel = .ok report) (fault : report.fault = some msg) :
    runWords g name xs fuel = .error msg ∧ Nonempty (Authored files g name (xs.map HostInput.word) fuel {} msg) := by
  obtain ⟨result,⟨r⟩⟩ := words compiled run fault
  exact ⟨result,r.authored⟩

end ViveProofs.Diagnostics.Specialization
