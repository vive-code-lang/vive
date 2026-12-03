-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Captured.Read
import ViveProofs.CoreSyntax.Linked.Physical

/-! Literal fault positions in standalone physical Core text, with original procedure boundaries. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source (Declaration statement)
open Vive.Source.Rows (all)
open CoreSyntax

/-- The emitting command occupies a physical line strictly between the
    owning procedure's declaration and its closing end. The line's
    complete scalar token sequence is available through 'instruction'. -/
structure Literal (path text : String) (line : Line) where
  source : Declaration
  interval : File.Site (some path) (all text).toList source
  header : File.At text (some path) (all text).toList source.header
  instruction : CoreSyntax.Linked.PhysicalPC text path line
  emitted : instruction.command = ["fault"]
  last : Vive.Source.Rows.Row
  closing : (all text)[last.number - 1]? = some last
  end_ : File.written last = ["end"]
  inside : source.header.number < instruction.original.number ∧ instruction.original.number < last.number

theorem Command.atLine (c : Command files path text i line)
    (site : ∃ rows stop, File.Document text rows stop ∧ File.Site (some path) rows c.declaration) :
    Nonempty (Literal path text line) := by
  obtain ⟨rows,stop,doc,interval⟩ := site
  obtain ⟨head,last,close,end_,pos⟩ := interval.positions doc
  have member : c.row ∈ c.declaration.body.toList := List.mem_of_getElem? (i := i) (by simpa using c.at_)
  obtain ⟨⟨r,index,at_,src⟩,bounds⟩ := pos c.row member
  let ws := File.written r
  have loc := c.location
  have fault := c.explicit_
  rw [src] at loc fault bounds index
  have all_ := doc.all
  have same : rows = (all text).toList := by rw [all_]
  rw [same] at interval head close index
  have found : (all text)[r.number - 1]? = some r := by simpa [File.lineAt,File.located] using index
  let ins : CoreSyntax.Linked.PhysicalPC text path line := ⟨r,found,at_,loc,ws,
    (at_.words _).mp at_.written,(statement ws).1,(statement ws).2,CoreSyntax.Body.statement_iff.mp rfl,fun _ => fault⟩
  exact ⟨⟨c.declaration,interval,head,ins,fault,last,by simpa using close,end_,bounds⟩⟩

/-- A direct, standalone file can have import aliases and procedure
    renamings applied after parsing. -/
structure Plain (files : Vive.Source.Files) (path text : String) : Prop extends Reads files path where
  unprepared : files.frameImports[path]? = none
  format : File.standalone text

theorem Command.literal (c : Command files path text i line) (input : Plain files path text) :
    Nonempty (Literal path text line) := by
  have read : Vive.Source.parse text (some path) = .ok c.unit := by
    simpa [parseAt,input.unprepared] using c.parsed
  exact c.atLine (File.procedure_site input.format read c.member c.form.block)

end ViveProofs.Diagnostics.Captured
