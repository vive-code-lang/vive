-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Original.Issued
import ViveProofs.CoreSyntax.File.Immediate.Loaded

/-! A successful snapshot check gives grammar and location facts
    for immediate declarations and ordinary headers in each physical file
    in the import closure. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Source (Files Module)
open Vive.Frontend (SourceDeclarations declarations)
open Vive.Core (Checked Result)
open File.Immediate (originalFile)
open Grammar (Rules)

def SourceRows (g : Rules) (path text : String) (m : Module) (ds : SourceDeclarations) (out : Checked) :=
  ∀ d ∈ m.declarations.toList, ¬File.Immediate.Block d →
    ∃ row, File.Immediate.Here text (some path) d row ∧ Original.Issued g ds out path d row

def Snapshot (g : Rules) (files : Files) (out : Checked) :=
  ∃ modules ds, files.modules = .ok modules ∧ declarations modules = .ok ds ∧ Vive.Core.check ds.program = .ok out ∧
    Nominal.Conforms g modules out.records ∧
    (∃ fs, Schemas.Collection modules fs ∧ FrameRules.Conforms g modules) ∧
    ∀ path text, (path,text) ∈ files.texts → originalFile files path text →
      ∃ m ∈ modules, files.moduleAt path text = .ok m ∧ m.file = some path ∧
        Ordinary.Headers g text (some path) modules m ds ∧ SourceRows g path text m ds out

theorem Reference.snapshot (r : Reference md) (ok : Vive.Compiler.fromFiles files = .ok out) :
    Snapshot r.rules files out := by
  obtain ⟨modules,read,ok⟩ := Header.bind_iff.mp ok
  obtain ⟨ds,typed,run⟩ := Header.bind_iff.mp ok
  change Vive.Core.check ds.program = .ok out at run
  refine ⟨modules,ds,read,typed,run,r.nominalRules.conforms typed run,?_,?_⟩
  · obtain ⟨_,expanded,_⟩ := Header.bind_iff.mp typed
    unfold Vive.Frontend.Layouts.resolve Vive.Frontend.Layouts.withLayouts at expanded
    obtain ⟨fs,readFrames,_⟩ := Header.bind_iff.mp expanded
    have schemas := Schemas.frames_iff.mp readFrames
    exact ⟨fs,schemas,r.frames.conforms schemas⟩
  intro path text src fmt
  obtain ⟨m,unit,parsed⟩ := Linked.loaded ((Surface.modules_iff _ _).mp read) src
  have same := (Linked.moduleAt_local (File.Immediate.textual fmt) parsed).1
  refine ⟨m,unit,parsed,same,r.loaded_headers fmt parsed typed unit,?_⟩
  intro d mem single
  obtain ⟨row,pos⟩ := File.Immediate.loaded fmt parsed mem single
  have facts := Original.issued r typed run unit mem pos
  exact ⟨row,pos,by simpa [same] using facts⟩

/-- Return the checked snapshot and the source facts for its selected files. -/
def Reference.readSnapshot (r : Reference md) (files : Files) : Result {out : Checked // Snapshot r.rules files out} :=
  match ok : Vive.Compiler.fromFiles files with
  | .ok out => .ok ⟨out,r.snapshot ok⟩
  | .error why => .error why

end ViveProofs.CoreSyntax.Ebnf
