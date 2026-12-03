-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Blocks
import Vive.Surface.Framed
import Vive.Surface.Frame.Logical
import Vive.Surface.Frame.Module

/-! Read the bodies of a Core module, including embedded Surface
    blocks, indented logical bodies and previously prepared interfaces. -/
namespace Vive.Source

structure Embedded where
  frames : Array (Declaration × Array Surface.Token × Surface.Frame.RecordShapes) := #[]
  values : Array (Nat × Option String × Nat × String) := #[]

namespace Bodies

def logicalHead (s : Substring) :=
  ["fn ","private fn ","policy fn ","extern ","pub extern "].any fun k => (s.dropPrefix? k.toSubstring).isSome

def isPlaceDeclaration (s : Substring) :=
  ["places ","places:"].any fun p => (s.dropPrefix? p.toSubstring).isSome

def isNamespace (s : Substring) :=
  s.trimRight == "namespace".toSubstring || (s.dropPrefix? "namespace ".toSubstring).isSome

def namespacePrefix (path : String) (line : Nat) (s : Substring) : Except String String :=
  match lineTokens s with
  | ["namespace"] => pure ""
  | ["namespace",name] =>
    if Identifier.valid name then pure (name ++ "_")
    else Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"
  | _ => Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"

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

def Context.path (ctx : Context) := ctx.file.getD "<source>"

structure State where
  blocks : Blocks.State
  embedded : Embedded := {}
  arithmetic : WordArithmetic := .checked
  defaults : Surface.Frame.PlaceTypes := {}
  qualifier : String := ""

def State.append (s : State) (group : Array Declaration) : State :=
  {s with blocks.result.declarations := s.blocks.result.declarations ++ group}

inductive Directive where
  | surface (owner : Declaration)
  | arithmetic
  | namespace_
  | places
  | metadata
  | interface (until_ : Rows.Cursor) (declarations : Array Declaration)
  | logical

def directive (prepared : Interfaces) (row : Rows.Row) (current : Option Declaration) : Option Directive := Id.run do
  let slice := row.slice
  if let some decl := current then
    if decl.procedure.isSome && decl.body.isEmpty && (slice.trimLeft.dropPrefix? "surface ".toSubstring).isSome then
      return some (.surface decl)
  else
    if (slice.dropPrefix? "arithmetic ".toSubstring).isSome then return some .arithmetic
    if (slice.dropPrefix? "import proc ".toSubstring).isSome then return some .metadata
    if isNamespace slice then return some .namespace_
    if isPlaceDeclaration slice then return some .places
    if (slice.dropPrefix? "signature ".toSubstring).isSome then return some .metadata
  if let some (last,after,ds) := prepared[row.number]? then return some (.interface ⟨after.byteIdx,last⟩ ds)
  if current.isNone && logicalHead slice then return some .logical
  return none

abbrev Step := Except String (State × Rows.Extent)

def Context.surface (ctx : Context) (row : Rows.Row) (state : State) (decl : Declaration) : Step := do
  let (physical,dest) ← match lineTokens row.slice with
    | ["surface","{"] => pure (false,none)
    | ["surface","->",n,"{"] => pure (false,some n)
    | ["surface","frame","{"] => pure (true,none)
    | _ => decl.header.problem "expected surface {, surface -> place {, or surface frame {"
  let source := row.slice.str
  let start := row.after
  let (bodyEnd,some last) := Rows.seek source (·.trim == "end".toSubstring) start
    | decl.header.problem "unterminated Surface procedure"
  let body := "{\n" ++ source.extract ⟨start.byte⟩ ⟨bodyEnd.byte-1⟩
  let mut d := decl
  let mut embedded := state.embedded
  let shapes := state.blocks.shapes
  if physical then
    let tokens ← Surface.lexFrame ctx.path body row.number
    if ctx.retain then embedded := {embedded with frames := embedded.frames.push (d,tokens,shapes)}
    else
      d := (← Surface.Frame.lower ctx.path ctx.file d tokens
        (shapes := shapes) (calls := ctx.calls) (tables := ctx.tables))[0]!
  else
    let entry := (state.blocks.result.declarations.size,dest,row.number,body)
    embedded := {embedded with values := embedded.values.push entry}
  let blocks := {state.blocks.publish d with current := none}
  return ({state with blocks,embedded},start.extent last.after)

def topLevel (row : Substring) := !row.trim.isEmpty && !row.front.isWhitespace && row.front != '#'

def Context.logical (ctx : Context) (row : Rows.Row) (state : State) : Step := do
  let header := ctx.headers[row.number]!
  if header.declaration.words.head? == some "foreign" then
    let ds ← Surface.Frame.Interface.elaborate ctx.calls header.declaration
    return (state.append ds,{})
  let source := row.slice.str
  let start := row.after
  let (stop,_) := Rows.seek source topLevel start
  let body := source.extract ⟨start.byte⟩ ⟨stop.byte⟩
  let group ← Surface.Frame.Logical.lower ctx.path ctx.file header body (row.number + 1)
    state.blocks.shapes ctx.calls state.blocks.framePlaces state.defaults state.arithmetic ctx.tables state.qualifier ctx.codes
  return (state.append group,start.extent stop)

def Context.elaborate (ctx : Context) (state : State) (d : Declaration) : Except String State := do
  let shapes := state.blocks.shapes.add d.words
  let ds ← if d.words.head? == some "codes" then
      -- parseCore remaps the generated rows and their diagnostics together.
      Surface.Frame.CodeColumns.elaborate ctx.codes d id
    else Surface.Frame.Interface.elaborate ctx.calls d
  return {state.append ds with blocks.shapes := shapes}

def Context.step (ctx : Context) (row : Rows.Row) (state : State) : Step := do
  match directive ctx.interfaces row state.blocks.current with
  | none =>
    let blocks ← state.blocks.read ctx.calls.nominals ctx.file row
    return ({state with blocks},{})
  | some (.surface decl) => ctx.surface row state decl
  | some .arithmetic =>
    let some mode := Surface.Frame.arithmeticMode? row.slice
      | Surface.failAt ctx.path (Surface.Site.atPosition row.number 1) "S_SYNTAX" "expected arithmetic checked or wrapping"
    return ({state with arithmetic := mode},{})
  | some .metadata => return (state,{})
  | some .namespace_ =>
    let qualifier ← namespacePrefix ctx.path row.number row.slice
    return ({state with qualifier},{})
  | some .places =>
    let defaults ← Surface.Frame.Logical.placeTypes ctx.path row.number row.slice.toString state.defaults
    return ({state with defaults},{})
  | some (.interface stop ds) => return (← ds.foldlM ctx.elaborate state, row.after.extent stop)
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
