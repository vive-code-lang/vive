-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.NumericTables
import Vive.Source.Bodies.Dispatch
import Vive.Source.Blocks
import Vive.Source.FileNames
import Vive.Surface.Export.Sharing
import Vive.Surface.Frame.CodeColumns
import Vive.Surface.Frame.Logical
import Vive.Surface.Frame.Statements

/-! Read physical procedures and lower indented logical bodies using
    the declarations prepared by the header pass. -/
namespace Vive.Source
namespace Bodies

structure Context where
  file : Option String
  headers : Headers
  interfaces : Interfaces
  calls : Surface.Frame.Callables
  tables : Surface.Frame.Tables
  codes : Surface.Frame.Codes
  shapes : Surface.Frame.RecordShapes
  sites : Array Surface.Frame.RowOrigin := #[]

def Context.path (ctx : Context) := ctx.file.getD "<source>"

structure State where
  helpers : Surface.GeneratedHelpers := {}
  blocks : Blocks.State

def State.append (s : State) (group : Array Declaration) : State :=
  {s with blocks.result.declarations := s.blocks.result.declarations ++ group}

def State.appendFrame (s : State) (group : Array Declaration) : State :=
  let (helpers,group) := s.helpers.collect group
  {s.append group with helpers}

abbrev Step := Except String (State × Rows.Extent)

/-- Module origins also occur on raw instructions. Only private names
    need the lexical rewriting done when lowering a logical body. -/
def needsFrame (site : Surface.Frame.RowOrigin) : Bool :=
  site.fragment.any fun row => row.keys.fold (fun found _ k => found || !k.marks.isEmpty) false

/-- Unstructured operands have no lexical identity for a fragment local. -/
def Context.requirePlain (ctx : Context) (first stop : Nat) : Except String Unit :=
  if live : first ≤ stop ∧ first-1 < ctx.sites.size then
    let site := ctx.sites[first-1]'live.2
    if needsFrame site then
      Surface.failAt ctx.path (.atPosition first 1) "S_SYNTAX"
        "use a fragment with private locals inside fn"
    else ctx.requirePlain (first+1) stop
  else .ok ()
termination_by stop+1-first

def Context.instructions (ctx : Context) (row : Rows.Row) (s : State) (d : Declaration) : Step := do
  let indent := AssemblyText.width row.slice
  let roles ← match AssemblyText.prepare row.slice with
    | .error e => Surface.failAt ctx.path (.atPosition row.number (indent+1)) "S_SYNTAX" e
    | .ok roles => pure roles
  let start := roles.start ctx.file row.number d.body
  let (stop,body) := AssemblyText.read roles row.slice.str indent ctx.file row.after start
  if let some r := instructionSelector? row then
    Surface.failAt ctx.path (.atPosition r.number (AssemblyText.width r.slice+1))
      "S_SYNTAX" "put instruction selections in an asm fragment or an assembly declaration"
  if body.size == start.size then
    Surface.failAt ctx.path (.atPosition row.number (indent+1)) "S_SYNTAX" "expected an indented assembly instruction"
  return ({s with blocks.current := some {d with body}},row.after.extent stop)

def Context.logical (ctx : Context) (row : Rows.Row) (state : State) (header : Surface.Frame.Logical.Header) : Step := do
  if header.instructions then
    ctx.requirePlain row.number row.number
    return ({state with blocks.current := some header.declaration},{})
  if header.declaration.words.head? == some "extern" then
    let ds ← Surface.Frame.Interface.elaborate ctx.calls header.declaration
    return (state.append ds,{})
  let (body,stop) := Rows.indented row
  let group ← Surface.Frame.Logical.lower ctx.path ctx.file header body (row.number + 1)
    state.blocks.shapes ctx.calls state.blocks.framePlaces ctx.tables ctx.codes ctx.sites
  return (state.appendFrame group,row.after.extent stop)

def Context.elaborate (ctx : Context) (row : Rows.Row) (state : State) (d : Declaration) : Except String State := do
  let ds ← if d.words.head? == some "codes" then
      -- parseCore remaps the generated rows and their diagnostics together.
      Surface.Frame.CodeColumns.elaborate (ctx.codes.columnScope d) d id
    else if NumericTables.starts d.words then NumericTables.read row d
    else
      let calls := if d.words matches "impl" :: _ | ["record",_,"dynamic",_] then
        Surface.Frame.Logical.bodyCalls ctx.calls ctx.sites else ctx.calls
      Surface.Frame.elaborateDeclaration calls state.blocks.shapes d
  return state.append ds

/-- A raw instruction in a family has the same operand origins as an
    indented body's tokens. Advance through the words already lexed,
    including the label and opcode, to recover each operand's column. -/
def Context.bindFields (ctx : Context) (row : Rows.Row) (current : Option Declaration)
    (line : Line) : Except String Line := do
  if ctx.sites.isEmpty || !current.any (·.procedure.isSome) then return line
  let (label,op :: args) := statement line.words | return line
  unless Surface.Frame.Callables.byteAccess op || args.any Core.ByteFields.isExtent do return line
  let calls := Surface.Frame.Logical.bodyCalls ctx.calls ctx.sites
  let mut rest := row.slice
  let mut column := 1
  let mut tokens := #[]
  for word in line.words do
    let next := rest.trimLeft
    column := column + (next.startPos.byteIdx - rest.startPos.byteIdx)
    tokens := tokens.push ((Surface.Site.atPosition row.number column).token word)
    column := column + word.length
    rest := next.drop word.length
  let head := if label.isSome then 2 else 1
  let words ← (tokens.toList.drop head).mapM fun t => do return {t with text := ← calls.extentAt t}
  let args ← calls.fieldArgs op words
  return {line with content := .text (line.words.take head ++ args)}

def Context.step (ctx : Context) (row : Rows.Row) (state : State) : Step := do
  match directive ctx.headers ctx.interfaces row state.blocks.current with
  | some .fileGroup =>
    if ctx.sites[row.number-1]?.any (fun site => !site.changes.isEmpty) then
      Surface.failAt ctx.path (Surface.Site.atPosition row.number 1) "S_SYNTAX"
        "file imports must be written outside templates"
    let (imports,extent) ← FileImport.readRow ctx.path row
    let group := imports.map fun d => ({header := ⟨d.line,d.words,ctx.file,1⟩} : Declaration)
    return (state.append group,extent)
  | some .moduleHeader =>
    let (_,extent) ← FileImport.moduleRow ctx.path row
    return (state,extent)
  | none =>
    ctx.requirePlain row.number row.number
    let blocks ← state.blocks.read ctx.calls.nominals ctx.file row (ctx.bindFields row state.blocks.current)
    return ({state with blocks},{})
  | some (.instructions decl) => ctx.instructions row state decl
  | some .metadata => return (state,{})
  | some (.interface stop ds) => return (← ds.foldlM (ctx.elaborate row) state, row.after.extent stop)
  | some (.logical header) => ctx.logical row state header

def Context.read (ctx : Context) (source : String) (shapes : Surface.Frame.RecordShapes) : Except String Module := do
  let initial : State := {blocks := {result := {file := ctx.file},shapes}}
  (← Rows.foldM source ctx.step {} initial).blocks.finished

end Bodies
end Vive.Source
