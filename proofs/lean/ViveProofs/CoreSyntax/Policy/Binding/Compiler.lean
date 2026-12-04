-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Authority

/-! Closed compiler admission from source text or captured files
    yields the physical source and the published callable worker.
    Open floating families have several specialized implementations.
    The single-worker result applies to other ordinary declarations. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Source (Module Declaration Files)
open Vive.Core (Proc Checked)
open Vive.Frontend (declarations SourceDeclarations Vocabulary)
open CoreSyntax.Linked (AuthoredWorker Physical FileWorker)
open Diagnostics.Captured (Textual)

structure Worker (ms : List Module) (ds : SourceDeclarations) (g : Checked) (m : Module) (d : Declaration) where
  vocabulary : Vocabulary
  source : Proc
  member : source ∈ ds.program.procs
  authored : AuthoredWorker ms vocabulary m d source
  selected : Single source → Nonempty (Published ds.program g source)

theorem Worker.concrete (w : Worker ms ds g m d) (mono : w.source.params = []) : Nonempty (Published ds.program g w.source) :=
  w.selected (.inr mono)

def LinkedFiles (files : Files) (ms : List Module) (ds : SourceDeclarations) (g : Checked) :=
  ∀ path text, (path,text) ∈ files.texts → Textual files path text →
    ∃ m ∈ ms, files.moduleAt path text = .ok m ∧
      ∀ d ∈ m.declarations.toList, Physical d.header.words →
        ∃ w : Worker ms ds g m d, w.source.origin = path ∧ Nonempty (FileWorker text path w.authored)

theorem fromFiles (ok : Vive.Compiler.fromFiles files = .ok g) :
    ∃ ms ds, files.modules = .ok ms ∧ declarations ms = .ok ds ∧ Vive.Core.check ds.program = .ok g ∧
      LinkedFiles files ms ds g := by
  obtain ⟨ms,ds,_,read,decl,identity,ok_,⟨v,all⟩⟩ := CoreSyntax.Linked.fromFiles_physical ok
  cases Except.ok.inj identity
  refine ⟨ms,ds,(Surface.modules_iff ..).mpr read,decl,ok_,fun path text captured format => ?_⟩
  obtain ⟨m,present,unit,every⟩ := all path text captured format
  refine ⟨m,present,unit,fun d here kind => ?_⟩
  obtain ⟨p,member,origin,w,proof⟩ := every d here kind
  exact ⟨⟨v,p,member,w,fun s => publish ok_ member (eligible (w:=w) s)⟩,origin,proof⟩

theorem fromSource (ok : Vive.Compiler.fromSource text = .ok g) (format : File.standalone text) :
    ∃ m ds, Vive.Source.parse text = .ok m ∧ declarations [m] = .ok ds ∧ Vive.Core.check ds.program = .ok g ∧
      ∀ d ∈ m.declarations.toList, Physical d.header.words →
        (∃ rows stop, File.Document text rows stop ∧ File.Site none rows d) ∧ Nonempty (Worker [m] ds g m d) := by
  obtain ⟨m,read,ok⟩ := Vive.Core.Result.bind_ok ok
  obtain ⟨ds,decl,checked⟩ := Vive.Core.Result.bind_ok ok
  obtain ⟨v,workers⟩ := CoreSyntax.Linked.declarations_prepared decl
  refine ⟨m,ds,read,decl,checked,fun d member kind => ⟨File.procedure_site format read member kind.block,?_⟩⟩
  have direct_ := (Bool.and_eq_true_iff.mp format).2
  rw [File.parse_standalone format] at read
  have fields := CoreSyntax.Linked.procedure_fields direct_ File.Original.none read member kind
  obtain ⟨p,mem,⟨w⟩⟩ := workers m List.mem_cons_self d member kind fields
  exact ⟨⟨v,p,mem,w,fun s => publish checked mem (eligible (w:=w) s)⟩⟩

end ViveProofs.CoreSyntax.Policy.Binding
