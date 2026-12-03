-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Source
import ViveProofs.CoreSyntax.File.Position

/-! Connect a typed worker's PC to a literal line of physical
    Core source, through parsing, layout expansion and linking. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (statement)
open Vive.Source.Rows (Row all)
open Vive.Core (Line)

theorem Physical.block (h : Physical (d : Vive.Source.Declaration).header.words) : File.ProcedureBlock d := by
  unfold File.ProcedureBlock Vive.Source.Declaration.words
  generalize d.header.words = ws at h ⊢
  cases h <;> rfl

structure PhysicalPC (text path : String) (emitted : Line) where
  original : Row
  position : (all text)[original.number-1]? = some original
  authored : File.Authored text original
  address : emitted.location = s!"{path}:{original.number}"
  words : List String
  lexical : Unicode.Sentence original.slice.toString.toList words
  label : Option String
  command : List String
  statement : Body.Statement words label command
  fault : emitted.words = ["fault"] → command = ["fault"]

theorem Worker.physical (w : Worker v m d p) (format : File.standalone text)
    (parsed : Vive.Source.parse text file = .ok m) (owns : d ∈ m.declarations.toList)
    (kind : Physical d.header.words) (site : w.assigned i pc line) :
    Nonempty (PhysicalPC text (file.getD (m.file.getD "")) line) := by
  obtain ⟨rows,stop,doc,interval⟩ := File.procedure_site format parsed owns kind.block
  obtain ⟨_,_,_,_,positions⟩ := interval.positions doc
  obtain ⟨src,hit,address,op⟩ := w.site site
  have member : src ∈ d.body.toList := List.mem_of_getElem? (i := i) (by simpa using hit)
  obtain ⟨⟨r,index,at_,rfl⟩,_⟩ := positions src member
  let ws := File.written r
  have original : (all text)[r.number-1]? = some r := by rw [←doc.all] at index; simpa [File.lineAt,File.located] using index
  exact ⟨⟨r,original,at_,address,ws,(at_.words _).mp at_.written,(statement ws).1,(statement ws).2,Body.statement_iff.mp rfl,op⟩⟩

theorem standalone_fault {pc : Nat} (format : File.standalone text) (parsed : Vive.Source.parse text file = .ok m)
    (run : Vive.Frontend.declarations [m] = .ok out) (member : p ∈ out.program.procs)
    (hit : p.body[pc]? = some row) (fault : row.words = ["fault"]) :
    ∃ source : PhysicalPC text (file.getD (m.file.getD "")) row, source.command = ["fault"] := by
  obtain ⟨decl⟩ := declarations_fault run member hit fault
  have file_ := List.mem_singleton.mp decl.member
  obtain ⟨origin⟩ := decl.worker.physical format (by rwa [file_]) decl.authored decl.form decl.assigned
  rw [file_] at origin
  exact ⟨origin, origin.fault fault⟩

end ViveProofs.CoreSyntax.Linked
