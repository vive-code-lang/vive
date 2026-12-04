-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.CapturedHeader
import ViveProofs.CoreSyntax.Linked.CapturedPolicy

/-! An emitted worker can be paired with the original physical
    procedure and its array of body rows. Import substitution
    may change the target of a direct call while preserving its
    opcode, argument syntax, labels and source index. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Declaration Module Files Line statement)
open Vive.Source.Rows (Row)
open Vive.Frontend (Vocabulary SourceDeclarations)
open Vive.Core (Proc)
open Diagnostics.Captured (Textual)

structure FileWorker {ms : List Module} {v : Vocabulary} {m : Module} {d : Declaration} {p : Proc}
    (text path : String) (w : AuthoredWorker ms v m d p) where
  lexical : CapturedHeader text path d.header.number w.original.frame
  lines : File.RowMap lexical.raw d

theorem FileWorker.tokens {i : Nat} (f : FileWorker text path w) (at_ : f.lexical.raw.body[i]? = some ln) :
    ∃ row : Row, (Vive.Source.Rows.all text)[ln.number - 1]? = some row ∧ File.Authored text row ∧
      Unicode.Sentence row.slice.toString.toList ln.words := by
  obtain ⟨_,_,_,_,rows⟩ := f.lexical.site.positions f.lexical.document
  obtain ⟨⟨r,index,auth,eq⟩,_⟩ := rows ln (List.mem_of_getElem? (i := i) (by simpa using at_))
  refine ⟨r,by rw [←f.lexical.document.all] at index; simpa using index,auth,?_⟩
  rw [eq]
  exact (auth.words _).mp auth.written

theorem FileWorker.target {target : String} {i : Nat} {w : AuthoredWorker ms v m d p} (f : FileWorker text path w)
    (at_ : f.lexical.raw.body[i]? = some ln) (mode : Call.Direct op) (form : (statement ln.words).2 = op :: target :: args) :
    ∃ row dst, d.body[i]? = some row ∧ Diagnostics.Captured.Row ln row ∧
      (statement row.words).2 = op :: dst :: args := by
  obtain ⟨row,e,same⟩ := Layouts.Matches.forward f.lines (i := i) (by simpa using at_)
  obtain ⟨to_,shape⟩ := same.kept.target_call mode form
  exact ⟨row,to_,by simpa using e,same,shape⟩

theorem FileWorker.initial {i : Nat} {w : AuthoredWorker ms v m d p} (f : FileWorker text path w)
    (at_ : d.body[i]? = some row) (mode : Call.Direct op) (form : (statement row.words).2 = op :: dst :: args) :
    ∃ ln target, f.lexical.raw.body[i]? = some ln ∧ Diagnostics.Captured.Row ln row ∧
      (statement ln.words).2 = op :: target :: args := by
  obtain ⟨ln,e,same⟩ := Layouts.Matches.index f.lines (i := i) (by simpa using at_)
  obtain ⟨from_,shape⟩ := same.kept.initial_call mode form
  exact ⟨ln,from_,by simpa using e,same,shape⟩

theorem FileWorker.policy {target : String} {i : Nat} {w : AuthoredWorker ms v m d p} (f : FileWorker text path w)
    (at_ : f.lexical.raw.body[i]? = some ln) (words : (statement ln.words).2 = op :: target :: args)
    (perm : op.startsWith "call.permit[") :
    ∃ row dst, Diagnostics.Captured.Row ln row ∧ (¬Schemas.marked '%' dst → Nonempty (PolicySite w i row op dst args)) := by
  obtain ⟨row,to_,hit,same,shape⟩ := f.target at_ (.inr ((Text.startsWith_iff ..).mp perm)) words
  exact ⟨row,to_,same,w.policy hit shape perm⟩

def PhysicalWorkers (files : Files) (select : String → String → Prop) (ms : List Module) (ds : SourceDeclarations) :=
  ∃ v, ∀ path text, (path,text) ∈ files.texts → select path text →
    ∃ m ∈ ms, files.moduleAt path text = .ok m ∧
      ∀ d ∈ m.declarations.toList, Physical d.header.words → ∃ p ∈ ds.program.procs, p.origin = path ∧
        ∃ w : AuthoredWorker ms v m d p, Nonempty (FileWorker text path w)

theorem physical_workers {select : String → String → Prop} (done : Vive.Compiler.fromFiles files cfg = .ok checked)
    (physical_ : ∀ path text, (path,text) ∈ files.texts → select path text → Textual files path text) :
    ∃ ms ds configured, Surface.OrderedModules files ms ∧ Vive.Frontend.declarations ms = .ok ds ∧
      cfg ds.program = .ok configured ∧ Vive.Core.check configured = .ok checked ∧ PhysicalWorkers files select ms ds := by
  obtain ⟨ms,ds,program,load,decl,⟨v,every⟩,setup,ok⟩ := Protocol.admit done physical_
  refine ⟨ms,ds,program,load,decl,setup,ok,v,fun path text hit accepted => ?_⟩
  obtain ⟨m,mem,read,typed⟩ := every _ _ hit accepted
  refine ⟨m,mem,read,fun d index form => ?_⟩
  obtain ⟨p,worker,loc,⟨w⟩,_⟩ := typed _ index form
  obtain ⟨header,rows⟩ := captured_rows (physical_ _ _ hit accepted) read index form w.opening
  exact ⟨p,worker,loc,w,⟨⟨header,rows⟩⟩⟩

theorem fromFiles_physical (done : Vive.Compiler.fromFiles files cfg = .ok checked) :
    ∃ ms ds configured, Surface.OrderedModules files ms ∧ Vive.Frontend.declarations ms = .ok ds ∧
      cfg ds.program = .ok configured ∧ Vive.Core.check configured = .ok checked ∧
      PhysicalWorkers files (Textual files) ms ds :=
  physical_workers done fun _ _ _ h => h

end ViveProofs.CoreSyntax.Linked
