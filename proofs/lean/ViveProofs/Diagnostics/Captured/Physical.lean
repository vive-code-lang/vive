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
  header : File.HeaderAt text (some path) (all text).toList source.header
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
    ∃ loc : Literal path text line, loc.source = d := by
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
  exact ⟨⟨d,interval,head,ins,fault,last,by simpa using close,end_,bounds⟩,rfl⟩

theorem Command.atLine (c : Command files path text i line)
    (site : ∃ rows stop, File.Document text rows stop ∧ File.Site (some path) rows c.declaration) :
    Nonempty (Literal path text line) := by
  obtain ⟨src,_⟩ := literalAt c.at_ c.location c.explicit_ site
  exact ⟨src⟩

/-- A direct, standalone file can have import aliases and procedure
    renamings applied after parsing. -/
structure Plain (files : Vive.Source.Files) (path text : String) : Prop where
  unprepared : files.frameImports[path]? = none
  format : File.direct text

open Vive.Source in
theorem parseAt_plain {files : Files} (absent : files.frameImports[path]? = none)
    (plain : needsFrameImports text = false) :
    parseAt files path text = parseCore text (some path) := by
  simp only [parseAt,absent]
  rw [File.parseCore_unexpanded plain File.Original.none]
  split <;> rfl

private theorem initial (c : Command files path text i line) (input : Plain files path text) :
    ∃ src : Literal path text line, src.source = c.declaration := by
  have read : Vive.Source.parseCore text (some path) = .ok c.unit := by
    have raw : Vive.Source.needsFrameImports text = false := by
      simpa using (Bool.and_eq_true_iff.mp input.format).1
    rw [←parseAt_plain input.unprepared raw]
    exact c.parsed
  exact literalAt c.at_ c.location c.explicit_ (File.procedure_read input.format read c.member c.form.block)

theorem Command.literal (c : Command files path text i line) (input : Plain files path text) :
    Nonempty (Literal path text line) := by
  obtain ⟨src,_⟩ := initial c input
  exact ⟨src⟩

/-- The snapshot points at the currently captured standalone text.
    Any prepared nominal scope keeps the original physical rows. -/
structure Textual (files : Vive.Source.Files) (path text : String) : Prop where
  format : File.direct text
  cache : files.frameImports[path]? = none ∨ File.Original files.preparedFrames[path]?

def Textual.all (files : Vive.Source.Files) := ∀ path text, (path,text) ∈ files.texts → Textual files path text

theorem Plain.textual (p : Plain files path text) : Textual files path text := ⟨p.format,.inl p.unprepared⟩

/-- Physical procedures may import groups of modules. Each group
    occupies one or more source rows and can issue several headers. -/
structure Unexpanded (files : Vive.Source.Files) (path text : String) : Prop where
  raw : Vive.Source.needsFrameImports text = false
  cache : files.frameImports[path]? = none ∨ File.Original files.preparedFrames[path]?

theorem Textual.unexpanded (h : Textual files path text) : Unexpanded files path text :=
  ⟨by simpa using (Bool.and_eq_true_iff.mp h.format).1,h.cache⟩

theorem Unexpanded.parse (input : Unexpanded files path text) (run : parseAt files path text = .ok m) :
    ∃ imports prep, File.Original prep ∧ Vive.Source.parseCore text (some path) imports prep = .ok m := by
  cases hit : files.frameImports[path]?
  · rw [parseAt_plain hit input.raw] at run
    exact ⟨_,none,File.Original.none,run⟩
  · simp only [parseAt,hit] at run
    exact ⟨_,_,input.cache.resolve_left (by simp [hit]),run⟩

theorem Command.linked (c : Command files path text i line) (input : Textual files path text) :
    ∃ src : Literal path text line, SameName src.source c.declaration := by
  cases binding : files.frameImports[path]? with
  | none =>
    obtain ⟨src,h⟩ := initial c ⟨binding,input.format⟩
    exact ⟨src,by rw [h]; exact fun t => t⟩
  | some imports =>
    have original : File.Original files.preparedFrames[path]? := by simpa [binding] using input.cache
    have read : Vive.Source.parseCore text (some path) imports files.preparedFrames[path]? = .ok c.unit := by
      simpa [parseAt,binding] using c.parsed
    have direct : File.direct text := input.format
    obtain ⟨_,_,doc,decl⟩ := File.procedure_named direct original read c.member c.form.block
    obtain ⟨raw,site,same,_,body⟩ := decl.original
    obtain ⟨line_,hit,position,words⟩ := body i _ c.at_
    have addr : line.location = (Vive.Frontend.locatedLine (c.unit.file.getD "") line_).location := by
      have file_ : c.row.file = line_.file := congrArg Prod.fst position
      have row : c.row.number = line_.number := congrArg (fun x => x.2.1) position
      rw [c.location]
      simp only [Vive.Frontend.locatedLine,file_,row]
    have fault : command line_.words = ["fault"] := by
      rw [←words.explicit_ c.explicit_]
      exact c.explicit_
    obtain ⟨src,eq⟩ := literalAt hit addr fault ⟨_,_,doc,site⟩
    obtain ⟨_,_,_,_,_,_,interval,_⟩ := site
    obtain ⟨p,sig,_⟩ := interval.declared
    exact ⟨src,by rw [eq,←same]; exact SameName.nominal _ sig⟩

theorem Command.textual (c : Command files path text i line) (input : Textual files path text) :
    Nonempty (Literal path text line) := by
  obtain ⟨src,_⟩ := c.linked input
  exact ⟨src⟩

/-- The printed procedure name is part of the original physical
    signature. Its parameters are represented separately. -/
def Literal.declared (s : Literal path text line) (name : String) :=
  ∃ p, s.source.procedure = some p ∧ Header.Declared s.source.header.words p ∧ Spelling p.name name

theorem Literal.name (src : Literal path text line) (h : Name src.source n) : src.declared n := by
  obtain ⟨_,_,_,_,_,_,interval,_⟩ := src.interval
  obtain ⟨proc,sig,header⟩ := interval.declared
  obtain ⟨other,read,which⟩ := h
  cases Option.some.inj (sig.symm.trans read)
  refine ⟨proc,sig,?_,?_⟩
  · rw [interval.opening]; exact header
  · rw [interval.sourceName] at which
    simpa using which

end ViveProofs.Diagnostics.Captured
