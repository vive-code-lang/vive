-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.NumericTables
import Vive.Source.LocalNames
import Vive.Source.Blocks
import Vive.Source.FileNames
import Vive.Surface.Frame.ColumnTypes
import Vive.Surface.Framed
import Vive.Surface.Frame.Logical
import Vive.Surface.Frame.Module
import Vive.Source.AssemblyText

/-! Read the bodies of a Core module, including embedded Surface
    blocks, indented logical bodies and previously prepared interfaces. -/
namespace Vive.Source

def Declaration.isTypedAssembly (d : Declaration) :=
  d.words.head? == some "asm" && d.procedure.any (·.frame.logical.isSome)

structure Embedded where
  frames : Array (Declaration × Array Surface.Token × Surface.Frame.RecordShapes) := #[]
  values : Array (Nat × Option String × Nat × String) := #[]

namespace Bodies

def isCodeSelection (s : Substring) := (s.dropPrefix? "codes:".toSubstring).isSome

def isHeaderDirective (s : Substring) :=
  LocalNames.starts s || isCodeSelection s || isSignatureDeclaration s || Surface.Frame.ColumnTypes.starts s

def isNamespace (s : Substring) :=
  s.trimRight == "namespace".toSubstring || (RowHead.begins s ["namespace"] && (LocalNames.typeNamespace? s).isNone)

def namespaceHeader (path : String) (line : Nat) (s : Substring) : Except String (String × Option String) :=
  match lineTokens s with
  | ["namespace"] => pure ("",none)
  | ["namespace",name] =>
    if Identifier.valid name then pure (name ++ "_",none)
    else Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"
  | ["namespace",name,"for",receiver] =>
    if Identifier.valid name && Identifier.valid receiver then pure (name ++ "_",some receiver)
    else Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace and receiver name"
  | _ => Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"

def namespacePrefix (path : String) (line : Nat) (s : Substring) : Except String String :=
  Prod.fst <$> namespaceHeader path line s

abbrev Headers := Std.HashMap Nat Surface.Frame.Logical.Header
abbrev Interfaces := Std.HashMap Nat (Nat × String.Pos × Array Declaration)

structure Context where
  file : Option String
  headers : Headers
  interfaces : Interfaces
  calls : Surface.Frame.Callables
  tables : Surface.Frame.Tables
  codes : Surface.Frame.Codes
  retain : Bool
  surfaceNotes : Bool := false
  sites : Array Surface.Frame.RowOrigin := #[]

def Context.path (ctx : Context) := ctx.file.getD "<source>"

structure State where
  helpers : Surface.GeneratedHelpers := {}
  blocks : Blocks.State
  embedded : Embedded := {}
  arithmetic : ArithmeticMode := .checked
  defaults : Surface.Frame.PlaceTypes := {}
  qualifier : String := ""

def State.append (s : State) (group : Array Declaration) : State :=
  {s with blocks.result.declarations := s.blocks.result.declarations ++ group}

def State.appendFrame (s : State) (group : Array Declaration) : State :=
  let (helpers,group) := s.helpers.collect group
  {s.append group with helpers}

inductive Directive where
  | surface (owner : Declaration)
  | instructions (owner : Declaration)
  | arithmetic
  | namespace_
  | places
  | metadata
  | note (following : Nat)
  | interface (until_ : Rows.Cursor) (declarations : Array Declaration)
  | logical
  | fileGroup

def directive (prepared : Interfaces) (row : Rows.Row) (current : Option Declaration) (surfaceNotes := false) : Option Directive := Id.run do
  let slice := row.slice
  if let some decl := current then
    if decl.procedure.isSome && decl.body.isEmpty && Braced.starts slice && !decl.isTypedAssembly then
      return some (.surface decl)
    if AssemblyText.header slice && decl.words.head? == some "asm" then
      return some (.instructions decl)
  else
    if surfaceNotes then
      if let some count := Surface.Lexer.noteRows? slice then return some (.note count)
    if RowHead.begins slice ["arithmetic"] then return some .arithmetic
    if fileGroupDirective slice then return some .fileGroup
    if RowHead.begins slice ["import","proc"] then return some .metadata
    if isNamespace slice then return some .namespace_
    if isPlaceDeclaration slice then return some .places
    if isHeaderDirective slice then return some .metadata
  if let some (last,after,ds) := prepared[row.number]? then return some (.interface ⟨after.byteIdx,last⟩ ds)
  if current.isNone && logicalHead slice then return some .logical
  return none

abbrev Step := Except String (State × Rows.Extent)

/-- Unstructured operands have no lexical identity for a fragment local. -/
def Context.requirePlain (ctx : Context) (first stop : Nat) : Except String Unit :=
  if live : first ≤ stop ∧ first-1 < ctx.sites.size then
    let site := ctx.sites[first-1]'live.2
    if site.fragment.isSome then
      Surface.failAt ctx.path (.atPosition first 1) "S_SYNTAX"
        "use a fragment with private locals inside fn or surface frame"
    else ctx.requirePlain (first+1) stop
  else .ok ()
termination_by stop+1-first

/-- Locate a selector before the first row outside the instruction block. -/
def instructionSelector? (header : Rows.Row) : Option Rows.Row :=
  let indent := AssemblyText.width header.slice
  let (_,row) := Rows.seek header.slice.str (fun s =>
    !AssemblyText.inside s indent || Surface.Frame.FamilyDirective.control s.trimLeft) header.after
  row.filter (fun r => AssemblyText.inside r.slice indent)

def selectsInstructions (row : Substring) :=
  AssemblyText.header row && (instructionSelector? ⟨0,row⟩).isSome

def Context.instructions (ctx : Context) (row : Rows.Row) (s : State) (d : Declaration) : Step := do
  let indent := AssemblyText.width row.slice
  let roles ← match AssemblyText.prepare row.slice with
    | .error e => Surface.failAt ctx.path (.atPosition row.number (indent+1)) "S_SYNTAX" e
    | .ok roles => pure roles
  let (stop,body) := AssemblyText.read roles row.slice.str indent ctx.file row.after d.body
  if let some r := instructionSelector? row then
    Surface.failAt ctx.path (.atPosition r.number (AssemblyText.width r.slice+1))
      "S_SYNTAX" "put instruction selections in an asm fragment or an assembly declaration"
  if body.size == d.body.size then
    Surface.failAt ctx.path (.atPosition row.number (indent+1)) "S_SYNTAX" "expected an indented assembly instruction"
  return ({s with blocks.current := some {d with body}},row.after.extent stop)

def Context.surface (ctx : Context) (row : Rows.Row) (state : State) (decl : Declaration) : Step := do
  let (physical,dest) ← match lineTokens row.slice with
    | ["surface","{"] => pure (false,none)
    | ["surface","->",n,"{"] => pure (false,some n)
    | ["surface","frame","{"] => pure (true,none)
    | _ => decl.header.problem "expected surface {, surface -> place {, or surface frame {"
  let some (last,body) ← Braced.ending row ctx.path physical
    | decl.header.problem "unterminated Surface procedure"
  let mut group := #[decl]
  let mut embedded := state.embedded
  let shapes := state.blocks.shapes
  if physical then
    let tokens ← Surface.lexFrame ctx.path body row.number
    let tokens := Surface.Frame.Logical.privateTokens ctx.sites tokens
    if ctx.retain then embedded := {embedded with frames := embedded.frames.push (decl,tokens,shapes)}
    else
      group ← Surface.Frame.lower ctx.path ctx.file decl tokens
        (shapes := shapes) (calls := ctx.calls) (tables := ctx.tables)
  else
    ctx.requirePlain row.number last.number
    let entry := (state.blocks.result.declarations.size,dest,row.number,body)
    embedded := {embedded with values := embedded.values.push entry}
  return ({state.appendFrame group with blocks.current := none,embedded},row.after.extent last.after)

def Context.logical (ctx : Context) (row : Rows.Row) (state : State) : Step := do
  let header := ctx.headers[row.number]!
  if header.declaration.isTypedAssembly then
    ctx.requirePlain row.number row.number
    return ({state with blocks.current := some header.declaration},{})
  if header.declaration.words.head? == some "foreign" then
    let ds ← Surface.Frame.Interface.elaborate ctx.calls header.declaration
    return (state.append ds,{})
  let (body,stop) := Rows.indented row
  let group ← Surface.Frame.Logical.lower ctx.path ctx.file header body (row.number + 1)
    state.blocks.shapes ctx.calls state.blocks.framePlaces state.defaults state.arithmetic ctx.tables state.qualifier ctx.codes ctx.sites
  return (state.appendFrame group,row.after.extent stop)

def Context.elaborate (ctx : Context) (row : Rows.Row) (state : State) (d : Declaration) : Except String State := do
  let shapes := state.blocks.shapes.declare d
  let ds ← if d.words.head? == some "codes" then
      -- parseCore remaps the generated rows and their diagnostics together.
      Surface.Frame.CodeColumns.elaborate (ctx.codes.columnScope d) d id
    else if NumericTables.starts d.words then NumericTables.read row d
    else Surface.Frame.elaborateDeclaration ctx.calls shapes d
  return {state.append ds with blocks.shapes := shapes}

def afterNote (r : Rows.Row) (count : Nat) :=
  (Rows.seekBy r.slice.str (fun _ k => if k = 0 then none else some (k-1)) r.after count).1

def Context.step (ctx : Context) (row : Rows.Row) (state : State) : Step := do
  match directive ctx.interfaces row state.blocks.current ctx.surfaceNotes with
  | some .fileGroup =>
    if ctx.sites[row.number-1]?.any (fun site => !site.changes.isEmpty) then
      Surface.failAt ctx.path (Surface.Site.atPosition row.number 1) "S_SYNTAX"
        "file imports must be written outside templates"
    let some imports := fileGroup? row
      | Surface.failAt ctx.path (Surface.Site.atPosition row.number 1) "S_SYNTAX"
          (if lineTokens row.slice matches "pub" :: "import" :: _ then "expected a file path after 'pub import'"
           else "expected one or more sibling file stems after 'imports'")
    let group := imports.map (fun dep => ({header := ⟨dep.line, ["import",dep.name], ctx.file, 1⟩} : Declaration))
    return (state.append group,{})
  | none =>
    ctx.requirePlain row.number row.number
    let blocks ← state.blocks.read ctx.calls.nominals ctx.file row
    return ({state with blocks},{})
  | some (.surface decl) => ctx.surface row state decl
  | some (.instructions decl) => ctx.instructions row state decl
  | some .arithmetic =>
    let some mode := Surface.Frame.arithmeticMode? row.slice
      | Surface.failAt ctx.path (Surface.Site.atPosition row.number 1) "S_SYNTAX" "expected arithmetic checked or wrapping, optionally followed by ambient"
    return ({state with arithmetic := mode},{})
  | some (.note n) => return (state,row.after.extent (afterNote row n))
  | some .metadata => return (state,{})
  | some .namespace_ =>
    let qualifier ← namespacePrefix ctx.path row.number row.slice
    return ({state with qualifier},{})
  | some .places =>
    let (defaults,mode) ← Surface.Frame.Logical.readPlaceSettings ctx.path row.number row.slice.toString state.defaults
    return ({state with defaults, arithmetic := mode.getD state.arithmetic},{})
  | some (.interface stop ds) => return (← ds.foldlM (ctx.elaborate row) state, row.after.extent stop)
  | some .logical => ctx.logical row state

def Context.finish (ctx : Context) (state : State) : Except String (Module × Embedded) := do
  let result ← state.blocks.finished
  if ctx.retain then return (result,state.embedded)
  let bodies := state.embedded.values
  if bodies.isEmpty then return (result,{})
  let declarations ← Surface.lowerFramedBodies ctx.path ctx.file result.declarations bodies ctx.calls
  return ({result with declarations},{})

def Context.read (ctx : Context) (source : String) (shapes : Surface.Frame.RecordShapes) : Except String (Module × Embedded) := do
  let initial : State := {blocks := {result := {file := ctx.file},shapes}}
  ctx.finish (← Rows.foldM source ctx.step {} initial)

end Bodies
end Vive.Source
