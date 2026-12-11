-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Inspect.Difference
import Vive.Compiler.Inspect.Site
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
  if let some pc := selector.toNat? then
    if pc < q.code.size then return [pc]
    throw s!"no PC {pc} in '{q.decl.name}'"
  if let ["line",n] := selector.splitOn ":" then
    if let some number := n.toNat? then
      let loc := s!"{q.decl.origin}:{number}"
      let pcs := (List.range q.code.size).filter (q.decl.body[·]!.location == loc)
      unless pcs.isEmpty do return pcs
      throw s!"no instruction in '{q.decl.name}' at {loc}"
  throw "expected a zero-based PC or line:N"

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

private structure RangeEdit where
  start : Nat
  stop : Nat
  text : String

/-- Where the omitted inputs of one positional run come from. -/
private inductive Supply where
  | scope
  | fields (path : String) (locals : Bool)
  | literal (spelling : String)
  deriving BEq

private def Supply.spelling : Supply → String
  | .scope => ".."
  | .fields path locals => ".." ++ path ++ if locals then " .." else ""
  | .literal token => ".." ++ token

private def Supply.extend? (a b : Supply) : Option Supply :=
  match a, b with
  | .fields p _, .scope | .scope, .fields p _ => some (.fields p true)
  | .fields p _, .fields q _ => if p == q then some a else none
  | _, _ => if a == b then some a else none

/-- Try a scalar literal or a named place, including a converted field.
    Only rechecking the enclosing procedure can authorize the edit. -/
private def inputSource? (e : Surface.Expr) (name : String) : Option Supply := do
  if let .boolean _ b := e then return .literal (toString b)
  let (sign,atom) := match e with
    | .unary { text := "-", .. } v => ("-",v)
    | _ => ("",e)
  if let .literal token _ := atom then return .literal (sign ++ token.text)
  if let .name t := atom then
    if t.isDecimal then return .literal (sign ++ t.text)
  let arg := match e with | .call _ #[value] => value | _ => e
  let (.name root,tail) := Surface.Frame.fieldPath arg | none
  let path := root.text :: tail
  guard (path.getLast? == some name)
  if tail.isEmpty then return .scope
  return .fields (".".intercalate path.dropLast) false

/-- The same ranges can supply call inputs and tuples of local results. -/
private abbrev Operand := Nat × Nat × Surface.Expr

private def located (parse : Surface.Parse Surface.Expr) : Surface.Parse Operand := do
  let first ← Surface.peek
  let arg ← parse
  let c ← get
  let last := c.tokens[c.pos-1]!
  return (first.column - 1, last.column - 1 + last.text.length, arg)

private def bestRange? (args : Array Operand) (names : List String) (call : Bool) : Option RangeEdit := do
  guard (!args.any (fun (_,_,e) => Surface.Frame.rangeArgument e))
  let mut run : Option (Nat × Supply) := none
  let mut best := none
  let mut saved := 0
  for ((start,stop,arg),name) in args.toList.zip names do
    let some source := inputSource? arg name | run := none; continue
    if !call && source == .scope then run := none; continue
    let prior := run.bind fun (begin_,last) => (last.extend? source).map (begin_,·)
    let (begin_,joined) := prior.getD (start,source)
    run := some (begin_,joined)
    let convertedField := !call && (arg matches .call ..) && (source matches .fields ..)
    unless prior.isSome || convertedField do continue
    let text := joined.spelling
    let gain := stop - begin_ - text.length
    if gain > saved then
      best := some {start := begin_, stop, text}
      saved := gain
  best

private def inputRange? (tokens : Array Surface.Token) (callee : Proc) : Option RangeEdit := do
  let left ← tokens.findIdx? (·.text == "(")
  let parser := Surface.Parser.arguments (located (Surface.Parser.argument true))
  let (args,_) ← (parser.finish {path:="",tokens,pos:=left+1,logicalFrame:=true}).toOption
  let fields := (callee.args.filter (·.live)).map (·.name)
  guard (args.size == fields.length || args.size + 1 == fields.length)
  bestRange? args (fields.drop (fields.length - args.size)) true

/-- A tuple uses the names on its left. Results at either exit can
    always share literals, even if a physical slot has several roles. -/
private def tupleRange? (tokens : Array Surface.Token) : Option RangeEdit := do
  let leaves := ["return","fail"].contains (← tokens[0]?).text
  let head ← if leaves then some 0 else tokens.findIdx? fun t => t.text == "=" || t.text == ":="
  let parser := Surface.Parser.commaList (located Surface.Frame.resultOperand)
  let (values,_) ← (parser.finish {path:="",tokens,pos:=head+1,logicalFrame:=true}).toOption
  let names := if leaves then List.replicate values.size "" else
    ((tokens.extract 0 head).toList.map (·.text)).filter (· != ",")
  guard (values.size == names.length)
  bestRange? values names false

/-- On a line with a total integer conversion, try an innermost
    application to a single place. Admission resolves type aliases. -/
private def bareRead? (row : String) (ts : Array Surface.Token) : Option RangeEdit := do
  let mut left? := none
  for i in [1:ts.size] do
    let t := ts[i]!
    if t.text == "(" then left? := some i
    if t.text != ")" then continue
    let some j := left? | continue
    left? := none
    let name := ts[j-1]!
    unless Identifier.valid name.text do continue
    let start := ts[j]!.column
    let path := ((row.drop start).take (t.column - 1 - start)).trim
    if (path.splitOn ".").all (fun n => Identifier.valid n) then
      return ⟨name.column-1, t.column, path⟩
  none

/-- Keep token columns relative to the authored line. For an inline
    body, the signature can have its own parentheses. -/
private def Point.inputLine? (site : Point) : Option (String × Array Surface.Token) := do
  let (_,line) ← site.source.toOption
  let h ← site.header?
  guard (Source.Bodies.logicalHead h.slice && line.number ≤ (Source.Rows.endIndented h.slice.str h.after).number)
  let row := line.slice.toString
  let tokens ← (Surface.lexFrame "" row line.number).toOption
  if h.number == line.number then
    let marker ← Surface.Authoring.inlineMarker? tokens
    return (row,tokens.filter (·.column > marker.column))
  return (row,tokens)

/-- Prefer an inferred type only when the new checked body is unchanged.
    Keeping the annotation can preserve a widening or a context for literals. -/
private def localEdits (row : String) (ts : Array Surface.Token) : List RangeEdit := Id.run do
  let some kw := ts[0]? | return []
  unless kw.text == "let" do return []
  let some name := ts[1]? | return []
  let some eq := ts.find? (·.text == "=") | return []
  let lhs := ((row.drop (name.column - 1)).take (eq.column - name.column)).trimRight
  let compact : RangeEdit := ⟨kw.column - 1, eq.column, lhs ++ " :="⟩
  if ts[2]?.any (·.text == ":") then
    return [{compact with text := name.text ++ " :="},compact]
  return [compact]

private def Point.proposals? (site : Point) (p : Checked) : Option (String × List RangeEdit) := do
  let q := site.original
  let (row,tokens) ← site.inputLine?
  let atLine ← (q.filterMapReachable fun op pc =>
    if q.decl.body[pc]!.location == site.location then some op else none).toOption
  let forward := do
    let [target] := atLine.filterMap Correspondence.Link.target | none
    inputRange? tokens (← p.findProc? target).decl
  let value := forward <|> tupleRange? tokens <|> do
    guard (atLine.any fun op => op matches .step (.scalar _ (.integer ⟨.bits,_,_⟩ ..)) ..)
    bareRead? row tokens
  let edits := value.toList ++ localEdits row tokens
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
    let texts := files.texts.map fun (f,t) => (f, if f == path then changed else t)
    let input : Source.Files := {texts, dependencies := files.dependencies, lexicalTexts := files.lexicalTexts.insert path changed}
    fromFiles (← input.restore files.surfaceCaptures.toList.toArray)
  let site := if shorten then Id.run (site.shorten p admit) else site
  return site.report (trials.map fun line => site.trial line (admit line))

def command (args : List String) : IO UInt32 := do
  let file :: name :: selector :: flags := args | IO.eprintln usage; return 2
  let some (shorten, trials) := options? flags | IO.eprintln usage; return 2
  try
    let files := (← CommandSource.capture file).files
    let program ← IO.ofExcept (fromFiles files)
    let root := files.texts.head!.1
    let name ← if (program.findProc? name).isSome then pure name
      else IO.ofExcept (Entries.inFile program root name files.surfaceModules[root]?)
    IO.println (← IO.ofExcept (atSite files program name selector trials shorten)).compress
    return 0
  catch err => IO.eprintln (toString err); return 1

end Vive.Compiler.Inspect
