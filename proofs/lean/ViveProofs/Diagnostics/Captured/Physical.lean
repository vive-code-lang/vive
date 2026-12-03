-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Captured.Read
import ViveProofs.CoreSyntax.Linked.Physical
import ViveProofs.CoreSyntax.File.Names.Position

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

private theorem literalAt {i : Nat} {d : Declaration} {src : Vive.Source.Line} {line : Line}
    (found_ : d.body[i]? = some src) (address : line.location = (Vive.Frontend.locatedLine base src).location)
    (op : command src.words = ["fault"])
    (site : ∃ rows stop, File.Document text rows stop ∧ File.Site (some path) rows d) :
    Nonempty (Literal path text line) := by
  obtain ⟨rows,stop,doc,interval⟩ := site
  obtain ⟨head,last,close,end_,pos⟩ := interval.positions doc
  have member : src ∈ d.body.toList := List.mem_of_getElem? (i := i) (by simpa using found_)
  obtain ⟨⟨r,index,at_,same_⟩,bounds⟩ := pos src member
  let ws := File.written r
  have loc := address
  have fault := op
  rw [same_] at loc fault bounds index
  have all_ := doc.all
  have same : rows = (all text).toList := by rw [all_]
  rw [same] at interval head close index
  have found : (all text)[r.number - 1]? = some r := by simpa [File.lineAt,File.located] using index
  let ins : CoreSyntax.Linked.PhysicalPC text path line := ⟨r,found,at_,loc,ws,
    (at_.words _).mp at_.written,(statement ws).1,(statement ws).2,CoreSyntax.Body.statement_iff.mp rfl,fun _ => fault⟩
  exact ⟨⟨d,interval,head,ins,fault,last,by simpa using close,end_,bounds⟩⟩

theorem Command.atLine (c : Command files path text i line)
    (site : ∃ rows stop, File.Document text rows stop ∧ File.Site (some path) rows c.declaration) :
    Nonempty (Literal path text line) := literalAt c.at_ c.location c.explicit_ site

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

/-- The snapshot points at the currently captured standalone text.
    Any prepared nominal scope keeps the original physical rows. -/
structure Textual (files : Vive.Source.Files) (path text : String) : Prop extends Reads files path where
  format : File.standalone text
  cache : files.frameImports[path]? = none ∨ File.Original files.preparedFrames[path]?

theorem Plain.textual (p : Plain files path text) : Textual files path text := ⟨p.toReads,p.format,.inl p.unprepared⟩

theorem Command.textual (c : Command files path text i line) (input : Textual files path text) :
    Nonempty (Literal path text line) := by
  cases binding : files.frameImports[path]? with
  | none => exact c.literal ⟨input.toReads,binding,input.format⟩
  | some imports =>
    have original : File.Original files.preparedFrames[path]? := by simpa [binding] using input.cache
    have read : Vive.Source.parseCore text (some path) imports files.preparedFrames[path]? = .ok c.unit := by
      simpa [parseAt,binding] using c.parsed
    have direct : File.direct text := (Bool.and_eq_true_iff.mp input.format).2
    obtain ⟨_,_,doc,decl⟩ := File.procedure_named direct original read c.member c.form.block
    obtain ⟨_,src,site,_,_,hit,_,position,words⟩ := decl.fault doc c.at_ c.explicit_
    apply literalAt (base := c.unit.file.getD "") hit _ _ ⟨_,_,doc,site⟩
    · have file_ : c.row.file = src.file := congrArg Prod.fst position
      have row : c.row.number = src.number := congrArg (fun x => x.2.1) position
      rw [c.location]
      simp only [Vive.Frontend.locatedLine,file_,row]
    · rw [←words]
      exact c.explicit_

end ViveProofs.Diagnostics.Captured
