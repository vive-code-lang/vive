-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Grant

/-! Visibility in the program produced during captured-file
    admission. Every source-spellable foreign branded parameter
    has an actual exposure grant in the defining physical file. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core (Proc Program Result Checked)
open Vive.Source (Module Files)
open Vive.Frontend (Vocabulary SourceDeclarations declarations)
open ViveProofs.Diagnostics.Captured (Textual)

def Authorized (files : Files) (v : Vocabulary) (p : Proc) :=
  ∀ arg ∈ p.args, ∀ id_ text, arg.brand = some id_ → id_.owner ≠ p.origin → arg.name ∈ Vive.Source.tokens text →
    Nonempty (Grant files id_ arg.name) ∧ v.types.resolve p.params "word" = .ok arg.ty

theorem ForeignFields.authorized (h : ForeignFields ms p.origin v p) (whole : Textual.all files)
    (read : Surface.OrderedModules files ms) : Authorized files v p := by
  intro arg mem id_ text tag foreign lex
  obtain ⟨provider,typed⟩ := h arg mem id_ text tag foreign lex
  exact ⟨grant whole read provider,typed⟩

def Sources (files : Files) (v : Vocabulary) (ms : List Module) (out : SourceDeclarations) :=
  ∀ path text, (path,text) ∈ files.texts → ∃ m ∈ ms, files.moduleAt path text = .ok m ∧ m.file = some path ∧
    ∀ d ∈ m.declarations.toList, Physical d.header.words → ∃ p ∈ out.program.procs,
      p.origin = path ∧ Nonempty (Worker v m d p) ∧ Authorized files v p

def Authority (files : Files) (configure : Program → Result Program) (checked : Checked) :=
  ∃ ms out program v, Surface.OrderedModules files ms ∧ declarations ms = .ok out ∧ Sources files v ms out ∧
    configure out.program = .ok program ∧ Vive.Core.check program = .ok checked

theorem fromFiles_grants (src : Textual.all files) (done : Vive.Compiler.fromFiles files configure = .ok checked) :
    Authority files configure checked := by
  obtain ⟨ms,out,program,read,front,⟨v,every⟩,setup,accept⟩ := fromFiles_visible done
  refine ⟨ms,out,program,v,read,front,?_,setup,accept⟩
  intro path text mem
  obtain ⟨m,member,run,origin,callable⟩ := every path text mem (src path text mem)
  refine ⟨m,member,run,origin,?_⟩
  intro d where_ shape
  obtain ⟨p,at_,same,worker,policy⟩ := callable _ where_ shape
  exact ⟨p,at_,same,worker,(same.symm ▸ policy).authorized src read⟩

end ViveProofs.CoreSyntax.Linked

