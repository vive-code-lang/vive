-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Inspect.Shortening
import Vive.Compiler.Inspect.Difference
import Vive.Compiler.Inspect.Site
import Vive.Compiler.SiteSelector
import Vive.Compiler.CommandSource
import Vive.Compiler.Entries
import Vive.Core.DebugInfo
import Vive.Surface.Authoring.Definition
import Vive.JsonOutput

/-! Check candidate lines in independent copies of the captured import closure. -/
namespace Vive.Compiler.Inspect

open Core
open JsonOutput (Value encode object)

def usage := "vive inspect FILE PROCEDURE (PC | line:N) [--shorten] [--try LINE]..."

def options? : List String → Option (Bool × List String)
  | [] => some (false,[])
  | "--shorten" :: more => (options? more).map fun (_,lines) => (true,lines)
  | "--try" :: line :: more => (options? more).map fun (shorten,lines) => (shorten,line :: lines)
  | _ => none

private def select (q : CheckedProc) (selector : String) : Result (List Nat) := do
  let some address := SiteSelector.parse? q.decl.origin selector | throw "expected a zero-based PC or line:N"
  let pcs := address.pcs q.code.size (q.decl.body[·]?)
  unless pcs.isEmpty do return pcs
  match address with
  | .pc pc => throw s!"no PC {pc} in '{q.decl.name}'"
  | .line loc => throw s!"no instruction in '{q.decl.name}' at {loc}"

private def rowAt? (text : String) (number : Nat) : Option Source.Rows.Row :=
  (Source.Rows.seekBy text (fun row _ => if row.number == number then none else some ()) {} ()).2

private def authored (sources : Source.Texts) (loc : String) : Result (String × Source.Rows.Row) := do
  let some (path,n) := sourceLine? loc | throw s!"no authored line at {loc}"
  let some text := sources.lookup path | throw s!"no captured source for {loc}"
  let some row := rowAt? text n | throw s!"no authored line at {loc}"
  return (path,row)

structure Point where
  original : CheckedProc
  location : String
  source : Result (String × Source.Rows.Row)
  fields : List (String × Value)

/-- Retain indentation and the rest of the captured file across independent trials. -/
def Point.replaceLine (point : Point) (replacement : String) : Result (String × String) := do
  if replacement.contains '\n' then throw "expected one replacement line"
  let (path,row) ← point.source
  let src := row.slice.str
  return (path,src.extract 0 row.slice.trimLeft.startPos ++ replacement.trimLeft ++
    src.extract row.slice.stopPos src.endPos)

def Point.header? (point : Point) : Option Source.Rows.Row := do
  let (file,row) ← point.source.toOption
  let (origin,head) ← sourceLine? point.original.decl.location
  guard (origin == file && head ≤ row.number)
  if head == row.number then return row
  rowAt? row.slice.str head

/-- Compare the selected procedure. An edit to a fragment can also
    affect other procedures, which the package-level query compares. -/
private def Point.accepted (point : Point) (replacement : String)
    (graph : Checked) : Result (Bool × Value) := do
  let before := point.original
  let q ← graph.procedure before.decl.name
  let diff := codeDifference? before.decl q.decl before.code q.code
  let same := diff.isNone
  let effects ← Effects.ofChecked graph
  let calls ← q.filterMapReachable fun _ pc =>
    if q.decl.body[pc]!.location == point.location then callAt graph effects q pc else none
  return (same,object <| [("line",encode replacement),("admitted",encode true),
    ("sameBody",encode same),("calls",encode calls)] ++ diff.toList.map fun d => ("difference",encode d))

def Point.trial (point : Point) (replacement : String) (admission : Result Checked) : Value :=
  match admission.bind (point.accepted replacement) with
  | .ok (_,row) => row
  | .error reason => object [("line",encode replacement),("admitted",encode false),("reason",encode reason)]

def Point.report (point : Point) (trials : List Value) :=
  object (("trials",encode trials) :: point.fields)

def point (sources : Source.Texts) (p : Checked) (name selector : String) : Result Point := do
  let q ← p.procedure name
  let pcs ← select q selector
  let e ← Effects.ofChecked p
  let sites ← siteReports p q e pcs
  let loc := q.decl.body[pcs.head!]!.location
  let source := authored sources loc
  let line := source.toOption.map (·.2.slice.toString)
  return ⟨q,loc,source,[("procedure",encode name),("sourceName",encode q.decl.sourceName),
    ("location",encode loc),("source",encode line),("effects",e.report q (q.decl.params.map Ty.var)),
    ("sites",encode sites)]⟩

/-- Keep token columns relative to the authored line. -/
private def Point.inputLine? (site : Point) : Option (String × Array Surface.Token) := do
  let (path,authoredRow) ← site.source.toOption
  let text ← (Source.Comments.read path authoredRow.slice.str).toOption
  let line ← if text == authoredRow.slice.str then pure authoredRow else rowAt? text authoredRow.number
  let h ← ({site with source := .ok (path,line)} : Point).header?
  guard (Source.Bodies.logicalHead h.slice)
  let (header,after_) ← (Source.Rows.tokens path h).toOption
  guard (line.number ≤ (Source.Rows.endIndented text after_).number)
  let row := authoredRow.slice.toString
  if line.number ≤ after_.number then
    let marker ← Surface.Authoring.inlineMarker? header
    return (row,header.filter fun t => t.line == line.number &&
      (t.line > marker.line || (t.line == marker.line && t.column > marker.column)))
  return (row,← (Surface.lex "" line.slice.toString line.number).toOption)

private def Point.proposals? (site : Point) (p : Checked) : Option (String × List RangeEdit) := do
  let q := site.original
  let (row,tokens) ← site.inputLine?
  let atLine ← (q.filterMapReachable fun op pc =>
    if q.decl.body[pc]!.location == site.location then some op else none).toOption
  let inputs? := do
    let [target] := atLine.filterMap Correspondence.Link.target | none
    let callee ← p.findProc? target
    let d := callee.decl
    let fields := if tokens.any (·.text == "invoke") then d.args else d.args.filter (·.live)
    let label := d.hostLabel
    return fields.map fun field => label field.name
  let conversion := atLine.any fun op => op matches .step (.scalar _ (.integer ⟨.bits,_,_⟩ ..)) ..
  let edits := spellingEdits row tokens inputs? conversion
  guard (!edits.isEmpty && !p.procs.any fun r =>
    r.decl.name != q.decl.name && r.decl.body.any (·.location == site.location))
  return (row,edits)

/-- Admission alone cannot show that the edit preserves arithmetic width,
    argument order, projected loans or exits. Compare the checked bodies. -/
def Point.shorten [Monad m] (site : Point) (p : Checked)
    (admit : String → m (Result Checked)) : m Point := do
  let some (row,edits) := site.proposals? p | return site
  for edit in edits do
    let line := row.take edit.start ++ edit.text ++ row.drop edit.stop
    let .ok next ← admit line | continue
    let .ok (true,trial) := site.accepted line next | continue
    let shorter := object [("start",encode edit.start),("stop",encode edit.stop),
      ("text",encode edit.text),("trial",trial)]
    return {site with fields := ("shorter",shorter) :: site.fields}
  return site

def atSite (files : Source.Files) (p : Checked) (name selector : String)
    (trials : List String) (shorten := false) : Result Value := do
  let sources := files.sourceTexts
  let site ← point sources p name selector
  let admit : String → Result Checked := fun line => do
    let (path,changed) ← site.replaceLine line
    let changed ← Source.Comments.read path changed
    let texts := files.texts.map fun (f,t) => (f, if f == path then changed else t)
    let input : Source.Files := {texts, dependencies := files.dependencies}
    fromFiles (← input.bindFrameImports)
  let site := if shorten then Id.run (site.shorten p admit) else site
  return site.report (trials.map fun line => site.trial line (admit line))

def command (args : List String) : IO UInt32 := do
  let file :: name :: selector :: flags := args | IO.eprintln usage; return 2
  let some (shorten, trials) := options? flags | IO.eprintln usage; return 2
  try
    let files := (← CommandSource.capture file).files
    let program ← checkFiles files
    let root := files.texts.head!.1
    let name ← IO.ofExcept (Entries.inspectFile program files root name)
    IO.println (← IO.ofExcept (atSite files program name selector trials shorten)).compress
    return 0
  catch err => IO.eprintln (toString err); return 1

end Vive.Compiler.Inspect
