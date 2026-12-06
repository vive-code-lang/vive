-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Surface.Document
import Lean.Data.Json

/-! Try source replacements in the exact lexical context of the owning
    indented functions. The result selects candidates for a joint check. -/
namespace Vive.Compiler.Inspect

open Surface.Authoring (Document)

deriving instance DecidableEq for Core.Check.Continuation, Source.Call, Source.Invocation,
  Source.CallMode, Source.SuppliedCall, Source.Instruction, Source.Line, Source.WordArithmetic,
  Core.IR.InterfaceMember, Source.Formal, Source.Field, Source.Exit, Source.LogicalCall,
  Source.Signature, Source.Procedure, Source.Declaration

/-- Half-open Unicode scalar offsets in the authored file. -/
structure Replacement where
  file : String
  start : Nat
  stop : Nat
  text : String
  deriving Lean.FromJson, Inhabited

private structure Candidate where
  id : Nat
  original : String
  column : Nat
  text : String

private abbrev ByLine := Std.HashMap Nat (Array Candidate)
private abbrev Plan := Std.HashMap String ByLine

private def lineAt (d : Document) (offset : Nat) : Nat := Id.run do
  let mut first := 0
  let mut last := d.starts.size
  while first+1 < last do
    let middle := (first+last)/2
    if d.starts[middle]! ≤ offset then first := middle else last := middle
  return first

private def prepare (texts : Std.HashMap String String) (edits : Array Replacement) : Except String Plan := do
  let mut docs : Std.HashMap String Document := {}
  let mut plan := {}
  for (edit,id) in edits.zipIdx do
    unless docs.contains edit.file do
      let some text := texts[edit.file]? | throw s!"no captured source for '{edit.file}'"
      docs := docs.insert edit.file (Document.ofString text)
    let doc := docs[edit.file]!
    if edit.start > edit.stop || edit.stop > doc.characterLength then
      throw s!"replacement {id} is outside '{edit.file}'"
    let i := lineAt doc edit.start
    let original := doc.extractCharacters edit.start edit.stop
    let row : Candidate := ⟨id,original,edit.start-doc.starts[i]!,edit.text⟩
    let file : ByLine := plan.getD edit.file {}
    let line := i+1
    plan := plan.insert edit.file (file.insert line ((file.getD line #[]).push row))
  return plan

private abbrev Reads := Std.HashMap Nat Bool

private def splice (text : String) (pos width : Nat) (value : String) :=
  text.take pos ++ value ++ text.drop (pos+width)

private def withoutPosition (line : Source.Line) := {line with number := 0,column := 0}

/-- A fresh read also refreshes negative lookups for incremental invalidation. -/
private def declaration (d : Source.Declaration) : Source.Declaration :=
  { d with
    header := withoutPosition d.header
    body := d.body.map withoutPosition
    missingCalls? := none
    missingTypes? := none
    memberLookups? := none }

def sameDeclaration (x y : Source.Declaration) := decide (declaration x = declaration y)

private def emitted (s : Source.Bodies.State) (start : Nat) :=
  let ds := s.blocks.result.declarations
  ds.extract start ds.size

private def Reads.trial (reads : Reads) (ctx : Source.Bodies.Context) (state : Source.Bodies.State)
    (row : Source.Rows.Row) (original : Array Source.Declaration) (plans : Plan) : Reads := Id.run do
  let (body,_) := Source.Rows.indented row
  let source := row.slice.toString ++ "\n" ++ body
  let doc := Document.ofString source
  let before := original.map declaration
  let mut reads := reads
  for i in [1:doc.starts.size] do
    if doc.starts[i]! == doc.characterLength then break
    let pos := row.number + i
    let site := ctx.sites[pos-1]?.getD {number := pos}
    let some byLine := plans[site.file.getD ctx.path]? | continue
    let some candidates := byLine[site.number]? | continue
    for edit in candidates do
      if !reads.getD edit.id true then continue
      let start := doc.starts[i]!+edit.column
      let stop := start+edit.original.length
      if stop > doc.characterLength || doc.extractCharacters start stop != edit.original then
        reads := reads.insert edit.id false
        continue
      let src := splice source start edit.original.length edit.text
      let row' := ({number := row.number-1} : Source.Rows.Cursor).row src
      if (Source.Rows.endIndented src row'.after).byte < src.utf8ByteSize then
        reads := reads.insert edit.id false
        continue
      let first := pos-1
      let removed := (edit.original.splitOn "\n").length
      let added := (edit.text.splitOn "\n").length
      let sites := if ctx.sites.isEmpty || removed == added then ctx.sites else
        ctx.sites.extract 0 first ++ Array.replicate added site ++ ctx.sites.extract (first+removed) ctx.sites.size
      let found := ({ctx with sites}).logical row' state
      let same := found.toOption.any fun (s,_) =>
        decide ((emitted s state.blocks.result.declarations.size).map declaration = before)
      reads := reads.insert edit.id same
  return reads

private def readFile (path source : String) (imports : Source.FrameInterface) (prepared : Source.FrameSource)
    (plans : Plan) : Except String Reads := do
  if !plans.contains path && !prepared.expansion.any (fun e => e.sites.any (fun s => s.file.any plans.contains)) then return {}
  let inputText := prepared.expansion.map (·.source) |>.getD source
  let ctx := Source.bodyContext (some path) imports prepared false
  let initial : Source.Bodies.State := {blocks := {result := {file := some path},shapes := imports.shapes}}
  let (_,reads) ← Source.Rows.foldM inputText (fun row (state,reads) => do
    let (after,skip) ← ctx.step row state
    let reads := if prepared.headers.contains row.number then
      reads.trial ctx state row (emitted after state.blocks.result.declarations.size) plans else reads
    return ((after,reads),skip)) {} (initial,({} : Reads))
  return reads

/-- Return one verdict per proposal, merging all uses of an authored span.
    File aliases connect exported template locations to captured disk paths. -/
def readReplacements (files : Source.Files) (texts : Std.HashMap String String) (edits : Array Replacement)
    (aliases : List (String × String) := []) : Except String (Array (Option Bool)) := do
  let mut plans ← prepare texts edits
  for (label,path) in aliases do
    if let some candidates := plans[path]? then plans := plans.insert label candidates
  let mut tasks := #[]
  for (path,src) in files.texts do
    let some prepared := files.preparedFrames[path]? | continue
    let imports := files.frameImports.getD path {}
    tasks := tasks.push (Task.spawn fun _ => readFile path src imports prepared plans)
  let mut reads : Reads := {}
  for t in tasks do
    for (id,same) in ← t.get do reads := reads.insert id (same && reads.getD id true)
  return edits.mapIdx fun i _ => reads[i]?

/-- Select the leftmost matching spans. Proposal order breaks ties at the same
    start offset. Build each resulting file in one sweep of its captured text. -/
def selectReplacements (texts : Std.HashMap String String) (edits : Array Replacement) (reads : Array (Option Bool)) :
    Array Nat × Std.HashMap String String := Id.run do
  let mut ids := #[]
  let mut files : Std.HashMap String (Array Nat) := {}
  for (e,id) in edits.zipIdx do
    if reads[id]! == some true then files := files.alter e.file (fun xs => some ((xs.getD #[]).push id))
  let mut overlay := texts
  let less := fun i j =>
    let x := edits[i]!.start
    let y := edits[j]!.start
    x < y || (x == y && i < j)
  for (file,indices) in files do
    let doc := Document.ofString texts[file]!
    let mut pos := 0
    let mut last : Option Nat := none
    let mut src := ""
    for i in indices.qsort less do
      let e := edits[i]!
      if e.start < pos || last == some e.start then continue
      src := src ++ doc.extractCharacters pos e.start ++ e.text
      pos := e.stop
      last := some e.start
      ids := ids.push i
    overlay := overlay.insert file (src ++ doc.extractCharacters pos doc.characterLength)
  return (ids.qsort (· < ·),overlay)

end Vive.Compiler.Inspect
